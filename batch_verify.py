import argparse
import glob
import os
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor, as_completed


def check_one(idx: int, tm: str, input_file: str, timeout: int):
    try:
        res = subprocess.run(
            ["python", "cegis_verifier.py", "--holdout", input_file, "--index", str(idx)],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        out = res.stdout
    except subprocess.TimeoutExpired:
        out = "TIMEOUT"

    if "NONHALT_PROVEN_INDUCTIVE" in out:
        return ("proven", tm)
    if "NOT_PROVEN(" in out:
        return ("open_sym", tm)
    return ("irreducible", tm)


def main():
    parser = argparse.ArgumentParser(description="Parallel Z3 batch verifier for TNF holdouts.")
    parser.add_argument("--input", default="outputs/bb6_holdouts.txt", help="Input holdout tables file")
    parser.add_argument("--out-dir", default="outputs", help="Directory for output classification files")
    parser.add_argument("--workers", type=int, default=os.cpu_count() or 4, help="Parallel worker count")
    parser.add_argument("--timeout", type=int, default=15, help="Per-machine timeout in seconds")
    parser.add_argument("--prefix", default="results", help="Output filename prefix")
    parser.add_argument("--keep-traces", action="store_true", help="Keep trace_holdout*.txt inside <out-dir>/traces/")
    args = parser.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)

    with open(args.input) as f:
        machines = [line.strip() for line in f if line.strip()]

    if not machines:
        print(f"No machines found in {args.input}")
        return

    proven, open_sym, irreducible = [], [], []

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = [
            pool.submit(check_one, i, tm, args.input, args.timeout)
            for i, tm in enumerate(machines)
        ]
        for done, fut in enumerate(as_completed(futures), 1):
            cat, tm = fut.result()
            if cat == "proven":
                proven.append(tm)
            elif cat == "open_sym":
                open_sym.append(tm)
            else:
                irreducible.append(tm)

            if done % 50 == 0 or done == len(machines):
                print(
                    f"[{done}/{len(machines)}] (workers={args.workers}) "
                    f"Z3_Proven={len(proven)} | Symbolic_Open={len(open_sym)} | Irreducible={len(irreducible)}"
                )

    for suffix, bucket in [
        ("z3_proven.txt", proven),
        ("symbolic_open.txt", open_sym),
        ("irreducible_core.txt", irreducible),
    ]:
        out_path = os.path.join(args.out_dir, f"{args.prefix}_{suffix}")
        with open(out_path, "w") as f:
            f.write("\n".join(bucket) + ("\n" if bucket else ""))

    if not args.keep_traces:
        for path in glob.glob("outputs/traces/trace_holdout*.txt"):
            os.remove(path)

    print(f"Saved classification outputs to {args.out_dir}/{args.prefix}_*.txt")


if __name__ == "__main__":
    main()
