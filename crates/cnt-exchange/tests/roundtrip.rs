//! Every export in `tests/corpus` (written by the fork) reads and prints back byte for byte: the
//! types here are the same as the fork's

use std::path::PathBuf;

fn corpus() -> Vec<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus/exports");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "json"))
        .collect();
    files.sort();
    files
}

#[test]
fn corpus_roundtrip() {
    let files = corpus();
    assert!(!files.is_empty());
    for f in files {
        let text = std::fs::read_to_string(&f).unwrap();
        let ex = cnt_exchange::read(&text).unwrap_or_else(|e| panic!("{}: {e}", f.display()));
        assert!(
            cnt_exchange::write(&ex) == text,
            "{}: not the same after a round trip",
            f.display()
        );
    }
}

#[test]
fn rejects_other_formats_and_versions() {
    let f = &corpus()[0];
    let text = std::fs::read_to_string(f).unwrap();
    let other = text.replacen("\"verus-cnt-exchange\"", "\"something-else\"", 1);
    assert!(matches!(
        cnt_exchange::read(&other),
        Err(cnt_exchange::ReadError::Format(_))
    ));
    let v2 = text.replacen("\"version\": \"1.0\"", "\"version\": \"2.0\"", 1);
    assert!(matches!(
        cnt_exchange::read(&v2),
        Err(cnt_exchange::ReadError::Version(_))
    ));
}
