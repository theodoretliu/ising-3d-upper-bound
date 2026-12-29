//! verify3 [--threads n] file
use std::io::Read;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let mut n = 12;
    let mut file = None;
    let mut i = 0;
    while i < a.len() {
        if a[i] == "--threads" {
            n = a[i + 1].parse().unwrap();
            i += 1;
        } else {
            file = Some(a[i].clone());
        }
        i += 1;
    }
    rayon::ThreadPoolBuilder::new().num_threads(n).build_global().unwrap();
    let mut s = String::new();
    std::fs::File::open(file.expect("usage: verify3 [--threads n] file")).unwrap().read_to_string(&mut s).unwrap();
    let v = verify3::run::verify(&s, &Default::default());
    std::process::exit(if v.accept { 0 } else { 1 });
}
