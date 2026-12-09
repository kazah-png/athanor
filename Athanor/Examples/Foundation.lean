/-
  ATHANOR — Foundational verified results.

  These are real theorems checked by the Lean kernel, used as grounding
  examples for the knowledge graph and as seed material for generalisation.
-/
import Athanor.Logic.Formula

-- Kernel evaluation of trial division on concrete numerals needs a deeper
-- recursion budget than the default; the work itself is genuine computation.
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace Athanor.Examples

open Athanor.Logic

/-- Sum of the first `n` odd numbers: `2 * (0 + 1 + ... + (n-1)) + n = n²`. -/
theorem sum_first_n_odds (n : Nat) :
    2 * (List.range n).sum + n = n * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp [List.range_succ, List.sum_append, Nat.mul_add, Nat.add_mul,
          Nat.mul_succ, Nat.one_mul] at *
    omega

/-- Every bounded exhaustive check can be lifted to a universal statement on
    the window. This is the logical form of ERIS's exhaustive searches. -/
theorem window_check_sound (p : Nat → Bool) (lo n : Nat)
    (h : (List.range n).all (fun i => p (lo + i)) = true) :
    ∀ k, lo ≤ k → k < lo + n → p k = true := by
  intro k hlo hk
  have hmem : k - lo ∈ List.range n := by
    rw [List.mem_range]; omega
  have hall := List.all_eq_true.mp h (k - lo) hmem
  have hk' : lo + (k - lo) = k := Nat.add_sub_cancel' hlo
  rwa [hk'] at hall

/-- 41 is prime (kernel evaluation of the trial-division test). -/
theorem prime_41 : IsPrime 41 := by decide

/-- `41 * 41 = 1681` is composite, with an explicit divisor. -/
theorem dvd_1681 : 41 ∣ 1681 := by decide

theorem not_prime_1681 : ¬ IsPrime 1681 := by decide

/-- The polynomial `n² + n + 41` is prime for `0 ≤ n < 40` — a finite,
    kernel-checked fact, and the launching point of a famous false conjecture. -/
theorem euler_poly_prime_below_40 :
    (List.range 40).all (fun n => isPrimeB (n * n + n + 41)) = true := by
  decide

/-- … but it fails at `n = 40`: the classical counterexample, kernel-checked. -/
theorem euler_poly_fails_at_40 : ¬ IsPrime (40 * 40 + 40 + 41) := by
  have h : 40 * 40 + 40 + 41 = 41 * 41 := by decide
  rw [h]
  exact not_prime_1681

/-- Exhaustive kernel check of the still-unproven conjecture `6 ∣ n³ − n`
    on a finite window. This is a verified *finite* fact; it does not prove the
    universal statement. -/
theorem div_six_below_200 :
    (List.range 200).all (fun n => decide (6 ∣ n ^ 3 - n)) = true := by
  decide

/-- Concrete sanity instance of the evaluator/semantics bridge: the bounded
    formula "for all n in [0,10), n = n" evaluates to `true`. -/
theorem evalB_demo :
    evalB (.allBelow 0 0 10 (.eq (.var 0) (.var 0))) (fun _ => 0) = some true := by
  decide

/-- Non-vacuity of the refutation direction on a false bounded instance. -/
theorem evalB_refutes_demo :
    evalB (.allBelow 0 0 10
      (.eq (.mul (.var 0) (.var 0)) (.var 0))) (fun _ => 0) = some false := by
  decide

end Athanor.Examples
