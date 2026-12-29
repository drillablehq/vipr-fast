use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use vipr_fast::check_vipr_file;

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let mut path: Option<PathBuf> = None;
    let mut threads: usize = 1;
    let mut show_stats = false;

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-j" | "--threads" => {
                let val = match args.next() {
                    Some(v) => v,
                    None => {
                        eprintln!("error: missing argument for {arg}");
                        return ExitCode::from(1);
                    }
                };
                match val.parse::<usize>() {
                    Ok(n) if n >= 1 => threads = n,
                    _ => {
                        eprintln!("error: invalid thread count '{val}' (must be >= 1)");
                        return ExitCode::from(1);
                    }
                }
            }
            "--stats" => show_stats = true,
            "-h" | "--help" => {
                println!("Usage: vipr-fast <certificate.vipr> [-j <threads>] [--stats]");
                return ExitCode::SUCCESS;
            }
            _ if arg.starts_with('-') => {
                eprintln!("error: unknown option '{arg}'");
                return ExitCode::from(1);
            }
            _ => path = Some(PathBuf::from(arg)),
        }
    }

    let Some(cert_path) = path else {
        eprintln!("Usage: vipr-fast <certificate.vipr> [-j <threads>] [--stats]");
        return ExitCode::from(1);
    };

    let t0 = Instant::now();
    match check_vipr_file(&cert_path, threads) {
        Ok(stats) => {
            let dt = t0.elapsed().as_secs_f64();
            println!("VERIFIED ({:.4}s, threads={})", dt, threads);
            if show_stats {
                println!(
                    "  cons={} ders={} | tier0_i128={} tier1_rns4={} tier2_big={} | weak={} uns={} asm={} sol={}",
                    stats.num_cons,
                    stats.num_ders,
                    stats.tier0_i128,
                    stats.tier1_rns4,
                    stats.tier2_big,
                    stats.weak_completed,
                    stats.uns_checked,
                    stats.asm_count,
                    stats.sol_cuts,
                );
            }
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("REJECTED: {msg}");
            ExitCode::from(2)
        }
    }
}
