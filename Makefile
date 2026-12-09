# ATHANOR developer tasks.
#
# Requires: elan/Lean (matching lean-toolchain) and a Rust toolchain.
# Windows users: run from Git Bash; `lake`/`cargo` must be on PATH.

SHELL := /bin/bash

.PHONY: all lean rust test fmt clippy demo bench integrity check clean

all: lean rust

lean:
	lake build

rust:
	cargo build --release

test:
	cargo test

fmt:
	cargo fmt --check

clippy:
	cargo clippy --all-targets -- -D warnings

demo:
	cargo run --release -- demo --dir artifacts/knowledge --artifacts artifacts --lean-root .

bench:
	cargo run --release -- bench --out benchmarks --lean-root .

integrity:
	cargo run --release -- integrity --dir artifacts/knowledge

check: lean fmt clippy test

clean:
	cargo clean
	rm -rf .lake artifacts benchmarks/results-*.json benchmarks/verification
