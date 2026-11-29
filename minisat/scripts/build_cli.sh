#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
task_cli_suffix=""
task_cli_objects="build/cli"
# Inline hot cross-module operations in release builds, including literal
# evaluation and the opaque floating-point wrappers.
task_cli_flags="-flto=thin"
if [ "${MS_CLI_SANITIZE:-0}" = 1 ]; then
    task_cli_suffix="-asan"
    task_cli_objects="build/cli-asan"
    task_cli_flags="-fsanitize=address,undefined -fno-omit-frame-pointer"
fi
mkdir -p "$task_cli_objects"
for source in c/minisat_*.c; do
    case "$source" in c/minisat_cli.c) continue;; esac
    component=$(basename "$source" .c)
    clang -std=c11 -Wall -Wextra -Werror -pedantic -O2 -g $task_cli_flags -c "$source" -o "$task_cli_objects/$component.o"
done
# Remove pre-lifecycle build objects with obsolete short names.
for object in "$task_cli_objects"/*.o; do
    case "$(basename "$object")" in minisat_*) ;; *) rm "$object";; esac
done
for mode in core simp; do
    case "$mode" in core) derived=0;; simp) derived=1;; esac
    for policy in checked source; do
        case "$policy" in checked) source_policy=0; policy_suffix="";; source) source_policy=1; policy_suffix="-source";; esac
        clang -std=c11 -Wall -Wextra -Werror -pedantic -O2 -g $task_cli_flags -DMS_MAIN_SIMP="$derived" -DMS_SOURCE_CLI="$source_policy" \
            c/minisat_cli.c "$task_cli_objects"/*.o -lz -lm -o "build/minisat-c-$mode$policy_suffix$task_cli_suffix"
    done
done
