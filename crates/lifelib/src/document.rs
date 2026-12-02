use crate::{
    Pattern,
    formats::{
        Format, Letter, Plaintext, PlaintextError, PlaintextRef, Rle, RleComments, RleError, RleRef,
    },
    utilities::{IterComments, Line},
};
use std::borrow::Cow;
use std::fmt;
use std::io::{BufWriter, Write};
use std::path::Path;
use thiserror::Error;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Document {
    pub metadata: Metadata,
    pub pattern: Pattern,
}

impl Document {
    pub fn display(&self, format: Format) -> DisplayDocument<'_> {
        DisplayDocument { doc: self, format }
    }

    pub fn load_from_str(s: &str, fc: FormatChoice) -> Result<Document, ParseDocumentError> {
        let format = match fc {
            FormatChoice::Autodetect => {
                Format::detect(s).ok_or(ParseDocumentError::AutodetectFailed)?
            }
            FormatChoice::Fixed(f) => f,
        };
        match format {
            Format::Plaintext => Ok(s.parse::<Plaintext>()?.into()),
            Format::Rle => Ok(s.parse::<Rle>()?.into()),
        }
    }

    pub fn load_from_file<P: AsRef<Path>>(
        p: P,
        fc: FormatChoice,
    ) -> Result<Document, ReadDocumentError> {
        let format = match fc {
            FormatChoice::Autodetect => {
                Format::identify(&p).ok_or(ReadDocumentError::AutodetectFailed)?
            }
            FormatChoice::Fixed(f) => f,
        };
        let s = std::fs::read_to_string(p)?;
        match format {
            Format::Plaintext => Ok(s.parse::<Plaintext>()?.into()),
            Format::Rle => Ok(s.parse::<Rle>()?.into()),
        }
    }

    pub fn dump_to_file(&self, p: &Path, fc: FormatChoice) -> Result<(), DumpDocumentError> {
        let format = match fc {
            FormatChoice::Autodetect => {
                Format::identify(p).ok_or(DumpDocumentError::AutodetectFailed)?
            }
            FormatChoice::Fixed(f) => f,
        };
        let mut fp = BufWriter::new(std::fs::File::create(p)?);
        write!(&mut fp, "{}", self.display(format))?;
        fp.flush()?;
        Ok(())
    }

    fn make_plaintext_metadata(&self) -> (Option<Cow<'_, Line>>, Cow<'_, [Line]>) {
        match &self.metadata {
            Metadata::Plaintext { name, comments } => {
                (name.as_ref().map(Cow::Borrowed), Cow::from(comments))
            }
            Metadata::Rle(rlecomm) => {
                let mut name = None;
                let mut comments = Vec::new();
                for (ty, text) in &rlecomm.0 {
                    match *ty {
                        Letter::NAME_TYPE if name.is_none() => {
                            name = Some(text.clone());
                        }
                        Letter::COMMENT_TYPE | Letter::ALT_COMMENT_TYPE => {
                            comments.push(text.clone());
                        }
                        _ => (),
                    }
                }
                (name.map(Cow::Owned), Cow::from(comments))
            }
        }
    }

    fn make_rle_comments(&self) -> Cow<'_, [(Letter, Line)]> {
        match &self.metadata {
            Metadata::Plaintext { name, comments } => {
                let mut rlecomm =
                    Vec::with_capacity(comments.len().saturating_add(usize::from(name.is_some())));
                if let Some(name) = name.clone() {
                    rlecomm.push((Letter::NAME_TYPE, name));
                }
                rlecomm.extend(comments.iter().cloned().map(|c| (Letter::COMMENT_TYPE, c)));
                Cow::from(rlecomm)
            }
            Metadata::Rle(comments) => Cow::from(&comments.0),
        }
    }

    pub fn pattern(&self) -> &Pattern {
        &self.pattern
    }

    pub fn pattern_mut(&mut self) -> &mut Pattern {
        &mut self.pattern
    }

    pub fn get_name(&self) -> Option<&Line> {
        match &self.metadata {
            Metadata::Plaintext { name, .. } => name.as_ref(),
            Metadata::Rle(comments) => comments.get_name(),
        }
    }

    pub fn set_name(&mut self, new_name: Line) {
        match &mut self.metadata {
            Metadata::Plaintext { name, .. } => *name = Some(new_name),
            Metadata::Rle(comments) => comments.set_name(new_name),
        }
    }

    pub fn get_owner(&self) -> Option<&Line> {
        match &self.metadata {
            Metadata::Plaintext { .. } => None,
            Metadata::Rle(comments) => comments.get_owner(),
        }
    }

    pub fn set_owner(&mut self, new_owner: Line) {
        match &mut self.metadata {
            Metadata::Plaintext { .. } => (),
            Metadata::Rle(comments) => comments.set_owner(new_owner),
        }
    }

    pub fn iter_comments(&self) -> IterComments<'_> {
        IterComments::new(self)
    }

    pub fn push_comment(&mut self, comment: Line) {
        match &mut self.metadata {
            Metadata::Plaintext { comments, .. } => comments.push(comment),
            Metadata::Rle(comments) => comments.0.push((Letter::COMMENT_TYPE, comment)),
        }
    }

    pub fn clear_metadata(&mut self) {
        match &mut self.metadata {
            Metadata::Plaintext { name, comments } => {
                *name = None;
                comments.clear();
            }
            Metadata::Rle(comments) => comments.0.clear(),
        }
    }

    pub fn push_rle_comment(&mut self, ty: Letter, text: Line) {
        match &mut self.metadata {
            Metadata::Plaintext { .. } => (),
            Metadata::Rle(comments) => comments.0.push((ty, text)),
        }
    }

    pub fn format(&self) -> Format {
        match self.metadata {
            Metadata::Plaintext { .. } => Format::Plaintext,
            Metadata::Rle(_) => Format::Rle,
        }
    }
}

impl std::str::FromStr for Document {
    type Err = ParseDocumentError;

    fn from_str(s: &str) -> Result<Document, ParseDocumentError> {
        Document::load_from_str(s, FormatChoice::Autodetect)
    }
}

impl From<Plaintext> for Document {
    fn from(value: Plaintext) -> Document {
        Document {
            metadata: Metadata::Plaintext {
                name: value.name,
                comments: value.comments,
            },
            pattern: value.pattern,
        }
    }
}

impl From<Document> for Plaintext {
    fn from(value: Document) -> Plaintext {
        if let Metadata::Plaintext { name, comments } = value.metadata {
            Plaintext {
                name,
                comments,
                pattern: value.pattern,
            }
        } else {
            let (name, comments) = value.make_plaintext_metadata();
            Plaintext {
                name: name.map(Cow::into_owned),
                comments: comments.into_owned(),
                pattern: value.pattern,
            }
        }
    }
}

impl From<Rle> for Document {
    fn from(rle: Rle) -> Document {
        Document {
            metadata: Metadata::Rle(rle.comments),
            pattern: rle.pattern,
        }
    }
}

impl From<Document> for Rle {
    fn from(value: Document) -> Rle {
        if let Metadata::Rle(comments) = value.metadata {
            Rle {
                comments,
                pattern: value.pattern,
            }
        } else {
            Rle {
                comments: RleComments(value.make_rle_comments().into_owned()),
                pattern: value.pattern,
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DisplayDocument<'a> {
    doc: &'a Document,
    format: Format,
}

impl fmt::Display for DisplayDocument<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.format {
            Format::Plaintext => {
                let (name, comments) = self.doc.make_plaintext_metadata();
                let ptref = PlaintextRef {
                    name: name.as_deref(),
                    comments: &comments,
                    pattern: &self.doc.pattern,
                };
                write!(f, "{ptref}")
            }
            Format::Rle => {
                let comments = self.doc.make_rle_comments();
                let rleref = RleRef {
                    comments: &comments,
                    pattern: &self.doc.pattern,
                };
                write!(f, "{rleref}")
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum FormatChoice {
    Autodetect,
    Fixed(Format),
}

impl From<Format> for FormatChoice {
    fn from(value: Format) -> FormatChoice {
        FormatChoice::Fixed(value)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Metadata {
    Plaintext {
        name: Option<Line>,
        comments: Vec<Line>,
    },
    Rle(RleComments),
}

#[derive(Clone, Debug, Eq, Error, PartialEq)]
pub enum ParseDocumentError {
    #[error("failed to detect file format type")]
    AutodetectFailed,
    #[error("failed to parse document as plaintext format")]
    Plaintext(#[from] PlaintextError),
    #[error("failed to parse document as RLE format")]
    Rle(#[from] RleError),
}

#[derive(Debug, Error)]
pub enum ReadDocumentError {
    #[error("failed to detect file format type")]
    AutodetectFailed,
    #[error("error reading file")]
    Io(#[from] std::io::Error),
    #[error("failed to parse document as plaintext format")]
    Plaintext(#[from] PlaintextError),
    #[error("failed to parse document as RLE format")]
    Rle(#[from] RleError),
}

#[derive(Debug, Error)]
pub enum DumpDocumentError {
    #[error("failed to detect file format type")]
    AutodetectFailed,
    #[error("error writing to file")]
    Io(#[from] std::io::Error),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rle_comment_roundtrip() {
        let s = concat!(
            "#O Richard K. Guy, 1969\n",
            "#c Not discovered by Conway\n",
            "#N Glider\n",
            "#C https://conwaylife.com/wiki/Glider\n",
            "x = 7, y = 7\n",
            "2$3bo$4bo$2b3o!\n",
        );
        let doc = s.parse::<Document>().unwrap();
        assert_eq!(doc.display(Format::Rle).to_string(), s);
    }
}
