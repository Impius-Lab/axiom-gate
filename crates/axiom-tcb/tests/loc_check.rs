use std::fs;
use std::path::Path;

fn count_lines_in_dir(dir: &Path) -> usize {
    let mut total = 0;
    if dir.is_dir() {
        for entry in fs::read_dir(dir).expect("Failed to read directory") {
            let entry = entry.expect("Failed to read entry");
            let path = entry.path();
            if path.is_dir() {
                total += count_lines_in_dir(&path);
            } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
                let content = fs::read_to_string(&path).expect("Failed to read file");
                let lines = content.lines().count();
                println!("{}: {} lines", path.display(), lines);
                total += lines;
            }
        }
    }
    total
}

#[test]
fn test_tcb_loc_strictly_under_2000() {
    let src_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let total_loc = count_lines_in_dir(&src_dir);
    println!("Total AXIOM TCB source LoC: {total_loc}");
    assert!(
        total_loc < 2000,
        "TCB source lines ({total_loc}) MUST be strictly < 2,000 LoC!"
    );
}
