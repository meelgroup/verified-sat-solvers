from pathlib import Path
import gzip
import random
import signal
import subprocess
import time

root = Path(__file__).resolve().parent.parent
work = root / "build" / "cli-tests"
work.mkdir(parents=True, exist_ok=True)


def parse_model(text: bytes):
    lines = text.decode().splitlines()
    assert lines and lines[0] == "SAT", lines
    vals = {}
    for tok in " ".join(lines[1:]).split():
        lit = int(tok)
        if lit == 0:
            break
        vals[abs(lit)] = lit > 0
    return vals


def check_cnf_model(cnf_bytes: bytes, model: dict[int, bool]):
    for line in cnf_bytes.decode().splitlines():
        line = line.strip()
        if not line or line.startswith(("p", "c")):
            continue
        lits = [int(x) for x in line.split() if int(x) != 0]
        assert any(model.get(abs(l), False) == (l > 0) for l in lits), (lits, model)


def truth_table_sat(nvars: int, clauses: list[list[int]]) -> bool:
    for mask in range(1 << nvars):
        if all(
            any((((mask >> (abs(l) - 1)) & 1) == 1) == (l > 0) for l in cl)
            for cl in clauses
        ):
            return True
    return False


inputs = {
    "empty": (b"p cnf 0 0\n", 10),
    "sat": (b"p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n", 10),
    "unsat": (b"p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", 20),
    "root": (b"p cnf 2 3\n1 0\n-1 2 0\n-2 0\n", 20),
    "badheader": (b"p wrong 2 1\n1 2 0\n", 3),
    "incomplete": (b"p cnf 2 1\n1 2", 3),
    "advisory": (b"p cnf 9 8\n1 2 0\n", 10),
}
for name, (data, _) in inputs.items():
    (work / f"{name}.cnf").write_bytes(data)
(work / "sat.cnf.gz").write_bytes(gzip.compress(inputs["sat"][0]))

count = 0
for mode in ["core", "simp"]:
    binary = root / "build" / f"minisat-c-{mode}"
    asan_binary = root / "build" / f"minisat-c-{mode}-asan"

    # Help and invalid-option handling
    for flags, rc in [
        (["--help"], 0),
        (["--help-verb"], 0),
        (["-unknown"], 1),
        (["-ccmin-mode=3"], 1),
        (["-var-decay=1"], 1),
    ]:
        res = subprocess.run([str(binary), *flags], cwd=root, capture_output=True, timeout=10)
        assert res.returncode == rc, (mode, flags, res)
        count += 1

    # Standard inputs on both release and ASan+UBSan binaries
    for b in [binary, asan_binary]:
        for name, (data, expected) in inputs.items():
            out_file = work / "result.txt"
            out_file.unlink(missing_ok=True)
            res = subprocess.run(
                [str(b), "-verb=0", str(work / f"{name}.cnf"), str(out_file)],
                cwd=root,
                capture_output=True,
                timeout=15,
            )
            assert res.returncode == expected, (b.name, name, res)
            assert b"Sanitizer" not in res.stderr, res
            if expected == 10 and name != "empty":
                check_cnf_model(data, parse_model(out_file.read_bytes()))
            elif expected == 20:
                assert out_file.read_bytes() == b"UNSAT\n"
            count += 1

    # Gzipped CNF and stdin
    out_file = work / "gz-result.txt"
    res = subprocess.run(
        [str(asan_binary), "-verb=0", str(work / "sat.cnf.gz"), str(out_file)],
        cwd=root,
        capture_output=True,
        timeout=15,
    )
    assert res.returncode == 10 and b"Sanitizer" not in res.stderr, res
    check_cnf_model(inputs["sat"][0], parse_model(out_file.read_bytes()))
    count += 1

    res = subprocess.run(
        [str(asan_binary), "-verb=0"],
        cwd=root,
        input=inputs["sat"][0],
        capture_output=True,
        timeout=15,
    )
    assert res.returncode == 10 and b"Sanitizer" not in res.stderr, res
    count += 1

    # Invalid floating-state cleanup under ASan+UBSan
    for flags in [["-rnd-seed=nan"], ["-rnd-seed=nan", "-rnd-init"]]:
        res = subprocess.run(
            [str(asan_binary), "-verb=0", *flags, str(work / "sat.cnf")],
            cwd=root,
            capture_output=True,
            timeout=15,
        )
        assert res.returncode == 0 and b"INDETERMINATE" in res.stdout, (mode, flags, res)
        assert b"Sanitizer" not in res.stderr, res
        count += 1

    # Out-of-domain literal codes and truncated gzip
    for bad in [
        b"2147483648 0\n",
        b"-2147483648 0\n",
        b"2147483647 0\n",
        gzip.compress(inputs["sat"][0])[:-5],
    ]:
        bad_path = work / "bad-input"
        bad_path.write_bytes(bad)
        res = subprocess.run(
            [str(asan_binary), "-verb=0", str(bad_path)],
            cwd=root,
            capture_output=True,
            timeout=10,
        )
        assert res.returncode == 3 and b"Sanitizer" not in res.stderr, (mode, res)
        count += 1

# Random 7-variable CNFs checked against truth table & model checker
rng = random.Random(913)
for sample in range(24):
    nvars = 7
    clauses = []
    for _ in range(16 + sample % 15):
        vs = rng.sample(range(1, nvars + 1), rng.randrange(2, 5))
        clauses.append([v if rng.randrange(2) else -v for v in vs])
    cnf = (
        f"p cnf {nvars} {len(clauses)}\n"
        + "\n".join(" ".join(map(str, c)) + " 0" for c in clauses)
        + "\n"
    ).encode()
    cnf_path = work / f"rand{sample}.cnf"
    cnf_path.write_bytes(cnf)
    sat = truth_table_sat(nvars, clauses)
    for mode in ["core", "simp"]:
        out_file = work / "rand-result.txt"
        out_file.unlink(missing_ok=True)
        res = subprocess.run(
            [str(root / "build" / f"minisat-c-{mode}-asan"), "-verb=0", str(cnf_path), str(out_file)],
            cwd=root,
            capture_output=True,
            timeout=15,
        )
        assert res.returncode == (10 if sat else 20) and b"Sanitizer" not in res.stderr, res
        if sat:
            check_cnf_model(cnf, parse_model(out_file.read_bytes()))
        count += 1

# Search-time garbage collection after simplifier turn-off (A8)
gc_rng = random.Random(4711)
gc_lines = 0
for sample in range(4):
    nvars = 40 + 10 * sample
    clauses = [
        [v if gc_rng.randrange(2) else -v for v in gc_rng.sample(range(1, nvars + 1), 3)]
        for _ in range(int(nvars * 4.26))
    ]
    cnf_path = work / f"gc{sample}.cnf"
    cnf_path.write_text(
        f"p cnf {nvars} {len(clauses)}\n"
        + "\n".join(" ".join(map(str, c)) + " 0" for c in clauses)
        + "\n"
    )
    out_file = work / "gc-result.txt"
    out_file.unlink(missing_ok=True)
    res = subprocess.run(
        [
            str(root / "build" / "minisat-c-simp-asan"),
            "-verb=2",
            "-gc-frac=0.0001",
            "-simp-gc-frac=0.0001",
            str(cnf_path),
            str(out_file),
        ],
        cwd=root,
        capture_output=True,
        timeout=20,
    )
    assert res.returncode in (10, 20) and b"Sanitizer" not in res.stderr, res
    if res.returncode == 10:
        check_cnf_model(cnf_path.read_bytes(), parse_model(out_file.read_bytes()))
    after = res.stdout.decode(errors="replace").split("Simplification time", 1)[-1]
    gc_lines += after.count("Garbage collection")
    count += 1
assert gc_lines > 0, "expected search-time GC after simplifier turn-off"

# Signal handling during hard search (PHP 14->13)
holes, pigeons = 13, 14
php = [[p * holes + h + 1 for h in range(holes)] for p in range(pigeons)]
for h in range(holes):
    for p in range(pigeons):
        for q in range(p + 1, pigeons):
            php.append([-(p * holes + h + 1), -(q * holes + h + 1)])
hard = work / "signal-hard.cnf"
hard.write_text(
    f"p cnf {holes * pigeons} {len(php)}\n"
    + "".join(" ".join(map(str, c)) + " 0\n" for c in php)
)
for mode in ["core", "simp"]:
    out_file = work / f"interrupt-{mode}.txt"
    out_file.unlink(missing_ok=True)
    args = [str(root / "build" / f"minisat-c-{mode}"), "-verb=0"]
    if mode == "simp":
        args.append("-no-pre")
    proc = subprocess.Popen(
        [*args, str(hard), str(out_file)],
        cwd=root,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    for _ in range(600):
        if out_file.exists() or proc.poll() is not None:
            break
        time.sleep(0.005)
    assert out_file.exists() and proc.poll() is None
    time.sleep(0.05)
    proc.send_signal(signal.SIGINT)
    stdout, stderr = proc.communicate(timeout=10)
    assert proc.returncode == 0 and b"INDETERMINATE" in stdout and out_file.read_bytes() == b"INDET\n"
    count += 1

print(f"{count} standalone C CLI + ASan/UBSan checks passed.")
