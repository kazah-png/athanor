# Benchmark suite — the unknown frontier (M1)

`athanor bench` runs a versioned suite (`SUITE_VERSION` in
`rust/orchestrator/src/bench.rs`) with three expectation classes:

* **provable** — the portfolio is expected to find a kernel-accepted proof;
* **refutable** — a counterexample exists in a small window and must produce a
  kernel-accepted certificate;
* **either** — proof, refutation or neither are all honest outcomes; this
  prevents score inflation by only attempting easy truths.

Recorded per problem: formalisation success, proof attempts, acceptance,
counterexample discovery, certificate acceptance, wall time and outcome.
`last.json` is the regression baseline; JANUS fails loudly if verified or
refuted counts drop.

Measured on 2026-12-09 (Lean 4.36.0):

| Problem | Expectation | Outcome |
|---|---|---|
| 2n = n + n | provable | verified (`omega`) |
| (n+1)² expansion | provable | verified (`simp_omega`) |
| sum of first n odds | provable | verified (`induction_simp_omega`) |
| commutativity of addition | provable | verified (`omega`) |
| Euler polynomial primality | refutable | refuted at n = 40 (certificate accepted) |
| n² = n + n | refutable | refuted at n = 1 (certificate accepted) |
| 6 ∣ n³ − n | either | inconclusive (no proof in 5 attempts, no counterexample ≤ 300) |
| n ≤ n² + 1 | either | verified (structural induction) |

Totals: 8/8 formalised, 5 verified, 2 refuted, 1 inconclusive.
