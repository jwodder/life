mod tickset;
mod ticktemplate;
use crate::tickset::TickSet;
use crate::ticktemplate::TickTemplate;
use anyhow::Context;
use clap::Parser;
use cmdutils::{DocumentExt, io_exit};
use lifelib::{
    Document, Edges, FormatChoice, Metadata, Pattern,
    formats::{Format, Letter, RleComments},
    sync_bounds,
};
use patharg::InputArg;
use std::path::{Path, PathBuf};

/// Advance Conway's Game of Life patterns
///
/// See <https://github.com/jwodder/life/tree/master/crates/tick> for more
/// information.
#[derive(Clone, Debug, Parser, PartialEq)]
struct Command {
    /// Embed the given comment in the output file.
    ///
    /// The text may contain `%d` placeholders which will be replaced by the
    /// tick number.
    ///
    /// This option may be specified multiple times.
    #[arg(short, long, value_name = "TEXT")]
    comment: Vec<TickTemplate>,

    /// Configure the behavior of the edges of the pattern's universe.
    ///
    /// Possible values (case insensitive):
    ///
    /// - dead [default]: Cells beyond the universe's bounds are dead and
    ///   cannot come to life
    ///
    /// - wrapx: The universe's x-axis wraps around so that the left edge is
    ///   connected to the right edge
    ///
    /// - wrapy: The universe's y-axis wraps around so that the top edge is
    ///   connected to the bottom edge
    ///
    /// - wrapxy: The universe's x- and y-axes both wrap around
    ///
    /// - growx: The universe's x-axis will be extended to the left or right as
    ///   necessary in order to accomodate new live cells
    ///
    /// - growy: The universe's y-axis will be extended to the top or bottom as
    ///   necessary in order to accomodate new live cells
    ///
    /// - growxy: The universe's x- and y-axes will both be extended as
    ///   necessary
    #[arg(
        short = 'E',
        long,
        default_value_t,
        value_name = "dead|wrapx|wrapy|wrapxy|growx|growy|growxy"
    )]
    edges: Edges,

    /// Set the pattern name to embed in the output file.
    ///
    /// The name may contain `%d` placeholders which will be replaced by the
    /// tick number.
    #[arg(short = 'N', long, value_name = "TEXT")]
    name: Option<TickTemplate>,

    /// Specify the number(s) of ticks to advance the input pattern by in order
    /// to produce the output.
    ///
    /// `NUMBERS` consists of one or more nonnegative integers and/or
    /// hyphenated inclusive ranges of nonnegative integers, all separated by
    /// commas.  If multiple tick numbers are specified, multiple outputs are
    /// produced, one for each specified tick number in the input pattern's
    /// history.
    #[arg(
        short = 'n',
        long = "number",
        default_value = "1",
        value_name = "NUMBERS"
    )]
    ticks: TickSet,

    /// Embed the given hash line in RLE output files.
    ///
    /// The argument must consist of an optional '#', an ASCII letter, a space,
    /// and then text.  The text may contain `%d` placeholders which will be
    /// replaced by the tick number.
    ///
    /// This option may be specified multiple times.
    #[arg(short = 'R', long, value_name = "LETTER TEXT", value_parser = parse_rle_comment_arg)]
    rle_comment: Vec<(Letter, TickTemplate)>,

    /// Adjust the bounds of the output patterns so that they are all equal and
    /// enclose all live cells between them.
    ///
    /// This only has an effect when `--edges` is set to a "grow" value.
    #[arg(short = 'S', long)]
    sync_bounds: bool,

    /// A file containing a Game of Life pattern.
    ///
    /// The file must either be in plaintext format with a `.cells` file
    /// extension or be in Run Length Encoded format with an `.rle` file
    /// extension.  Alternatively, `-` can be specified in order to read from
    /// standard input, in which case the format will be guessed based on
    /// initial content.
    infile: InputArg,

    /// Path at which to write the output pattern(s).
    ///
    /// The path's file extension must be `.cells` (to produce a plaintext
    /// file) or `.rle` (to produce an RLE file).
    ///
    /// The path may contain `%d` placeholders which will be replaced by the
    /// tick number.
    outfile: TickTemplate,
}

impl Command {
    fn run(mut self) -> anyhow::Result<()> {
        if self.outfile.is_literal() && self.ticks.is_more_than_one() {
            eprintln!(
                "tick: warning: multiple tick numbers selected but no placeholders included in output path"
            );
        }
        let saver = self.saver()?;
        let maxtick = self.ticks.maxvalue();
        let doc = Document::load_from_input(self.infile)?;
        let mut postproc = if self.sync_bounds
            && matches!(self.edges, Edges::GrowX | Edges::GrowY | Edges::GrowXY)
        {
            PostProcessor::syncer(saver)
        } else {
            PostProcessor::nil(saver)
        };
        for (i, p) in doc
            .pattern
            .with_edges(self.edges)
            .into_try_generations()
            .take(maxtick.saturating_add(1))
            .enumerate()
        {
            let p = p.with_context(|| format!("bounds error while computing generation {i}"))?;
            if self.ticks.contains(i) {
                postproc.process(i, p)?;
            }
        }
        postproc.finalize()?;
        Ok(())
    }

    fn saver(&mut self) -> anyhow::Result<Saver> {
        if let Some(ext) = self.outfile.extension()
            && let Some(format) = Format::iter().find(|f| f.has_extension(ext))
        {
            Ok(Saver {
                name: self.name.take(),
                comments: std::mem::take(&mut self.comment),
                rle_comments: std::mem::take(&mut self.rle_comment),
                format,
                outfile: self.outfile.clone(),
            })
        } else {
            anyhow::bail!("output path does not have a supported file extension");
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Saver {
    name: Option<TickTemplate>,
    comments: Vec<TickTemplate>,
    rle_comments: Vec<(Letter, TickTemplate)>,
    format: Format,
    outfile: TickTemplate,
}

impl Saver {
    fn save(&self, index: usize, pattern: Pattern) -> anyhow::Result<()> {
        let path = PathBuf::from(String::from(self.outfile.render(index)));
        if let Some(parent) = path.parent()
            && parent != Path::new("")
        {
            fs_err::create_dir_all(parent)?;
        }
        let mut doc = Document {
            metadata: Metadata::Rle(RleComments::default()),
            pattern,
        };
        if let Some(tmplt) = &self.name {
            doc.set_name(tmplt.render(index));
        }
        for tmplt in &self.comments {
            doc.push_comment(tmplt.render(index));
        }
        for (ty, tmplt) in &self.rle_comments {
            doc.push_rle_comment(*ty, tmplt.render(index));
        }
        doc.dump_to_file(&path, FormatChoice::Fixed(self.format))
            .with_context(|| format!("failed to write pattern to {}", path.display()))?;
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PostProcessor {
    SyncBounds {
        indices: Vec<usize>,
        patterns: Vec<Pattern>,
        saver: Saver,
    },
    Nil(Saver),
}

impl PostProcessor {
    fn syncer(saver: Saver) -> PostProcessor {
        PostProcessor::SyncBounds {
            indices: Vec::new(),
            patterns: Vec::new(),
            saver,
        }
    }

    fn nil(saver: Saver) -> PostProcessor {
        PostProcessor::Nil(saver)
    }

    fn process(&mut self, index: usize, pattern: Pattern) -> anyhow::Result<()> {
        match self {
            PostProcessor::SyncBounds {
                indices, patterns, ..
            } => {
                indices.push(index);
                patterns.push(pattern);
            }
            PostProcessor::Nil(saver) => saver.save(index, pattern)?,
        }
        Ok(())
    }

    fn finalize(self) -> anyhow::Result<()> {
        if let PostProcessor::SyncBounds {
            indices,
            patterns,
            saver,
        } = self
        {
            let patterns = sync_bounds(&patterns).context("failed to synchronize bounds")?;
            for (i, p) in std::iter::zip(indices, patterns) {
                saver.save(i, p)?;
            }
        }
        Ok(())
    }
}

fn main() -> std::process::ExitCode {
    io_exit(Command::parse().run())
}

fn parse_rle_comment_arg(s: &str) -> anyhow::Result<(Letter, TickTemplate)> {
    let s = s.strip_prefix('#').unwrap_or(s);
    let Some(ch) = s.chars().next() else {
        anyhow::bail!("empty string");
    };
    let ty = Letter::try_from(ch)?;
    let Some(text) = s[1..].strip_prefix(' ') else {
        anyhow::bail!("no space after type letter");
    };
    let tmplt = text.parse::<TickTemplate>()?;
    Ok((ty, tmplt))
}
