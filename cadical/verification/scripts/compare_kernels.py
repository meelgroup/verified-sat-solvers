#!/usr/bin/env python3
"""Compare standard and verified CaDiCaL on DIMACS CNFs."""

import argparse
from contextlib import contextmanager
import csv
import lzma
import os
from pathlib import Path
from random import Random
import shutil
import signal
import statistics
import sys
import tempfile
import time


@contextmanager
def plain_cnf(path):
    if path.suffix != ".xz":
        yield path
        return
    with tempfile.TemporaryDirectory(prefix="cadical-benchmark-") as directory:
        unpacked = Path(directory) / path.stem
        with lzma.open(path, "rb") as source, unpacked.open("wb") as destination:
            shutil.copyfileobj(source, destination)
        yield unpacked


def clauses(path):
    pending = []
    with path.open() as source:
        for line in source:
            words = line.split()
            if not words or words[0] in ("c", "p"):
                continue
            for word in words:
                literal = int(word)
                if literal:
                    pending.append(literal)
                else:
                    yield pending
                    pending = []
    if pending:
        raise ValueError(f"{path} ends with an unterminated clause")


def measure(binary, path, mode, timeout):
    argv = [str(binary), "-q", f"--verifiedkernel={mode}", str(path)]
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        actions = [
            (os.POSIX_SPAWN_DUP2, stdout.fileno(), 1),
            (os.POSIX_SPAWN_DUP2, stderr.fileno(), 2),
        ]
        start = time.monotonic()
        child = os.posix_spawn(argv[0], argv, os.environ, file_actions=actions)
        while True:
            pid, status, usage = os.wait4(child, os.WNOHANG)
            elapsed = time.monotonic() - start
            if pid:
                break
            if elapsed >= timeout:
                try:
                    os.kill(child, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                os.waitpid(child, 0)
                return None
            time.sleep(0.001)

        result = os.waitstatus_to_exitcode(status)
        if result not in (10, 20):
            stderr.seek(0)
            details = stderr.read().decode(errors="replace").strip()
            raise RuntimeError(f"{path}, mode {mode}, exit {result}\n{details}")
        if result == 10:
            stdout.seek(0)
            model = {
                int(literal)
                for line in stdout
                if line.startswith(b"v ")
                for literal in line.split()[1:]
                if literal != b"0"
            }
            if any(-literal in model for literal in model) or not all(
                any(literal in model for literal in clause) for clause in clauses(path)
            ):
                raise RuntimeError(f"{path}, mode {mode}, invalid SAT model")

        rss_unit = 1024**2 if sys.platform == "darwin" else 1024
        return (
            result,
            elapsed * 1000,
            (usage.ru_utime + usage.ru_stime) * 1000,
            usage.ru_maxrss / rss_unit,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("cnf", nargs="+", type=Path)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument(
        "--timeout", type=float, default=300,
        help="wall-clock limit per run in seconds (default: %(default)s)",
    )
    parser.add_argument("--sample", type=int, help="draw this many inputs without replacement")
    parser.add_argument("--seed", type=int, default=42, help="input sampling seed (default: 42)")
    args = parser.parse_args()
    if args.repeats < 1 or not 0 < args.timeout < float("inf"):
        parser.error("repeats and timeout must be positive and finite")
    paths = args.cnf
    if args.sample is not None:
        candidates = sorted(set(paths))
        if not 1 <= args.sample <= len(candidates):
            parser.error("sample size must be between 1 and the number of distinct inputs")
        paths = Random(args.seed).sample(candidates, args.sample)

    binary = args.binary.resolve()
    writer = csv.writer(sys.stdout)
    writer.writerow([
        "input", "mode", "completed", "timeout", "result",
        "median_wall_ms", "median_cpu_ms", "median_peak_mib",
    ])
    for path in paths:
        samples = {0: [], 1: []}
        timed_out = set()
        with plain_cnf(path) as unpacked:
            for repeat in range(args.repeats):
                for mode in ((0, 1) if repeat % 2 == 0 else (1, 0)):
                    if mode in timed_out:
                        continue
                    sample = measure(binary, unpacked, mode, args.timeout)
                    if sample is None:
                        timed_out.add(mode)
                    else:
                        samples[mode].append(sample)
        outcomes = {sample[0] for series in samples.values() for sample in series}
        if len(outcomes) > 1:
            raise RuntimeError(f"{path} produced both SAT and UNSAT")
        for mode, series in samples.items():
            results, wall, cpu, rss = zip(*series) if series else ([], [], [], [])
            medians = [
                round(statistics.median(metric), 3) if metric else ""
                for metric in (wall, cpu, rss)
            ]
            writer.writerow([
                path, mode, len(series), int(mode in timed_out),
                results[0] if results else "", *medians,
            ])
        sys.stdout.flush()


if __name__ == "__main__":
    main()
