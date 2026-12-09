/-
  ATHANOR — Term / formula language with kernel-checked semantics.

  The Rust subsystems (PROMETHEUS, ERIS, DAEDALUS) evaluate formulas
  computationally. That computation is *evidence*, never proof. What makes the
  evidence mathematically meaningful is the theorem `evalB_correct`: if the
  boolean evaluator returns `true`, the formula holds semantically; if it
  returns `false`, the formula is semantically false. Both directions are
  proved in Lean's kernel, so a computational counterexample is a genuine
  counterexample (given that the Rust AST and the Lean AST denote the same
  syntax, which is enforced by differential compilation tests).

  `evalB` is deliberately conservative: unbounded quantifiers (`allNat`,
  `existsNat`) evaluate to `none`, and `none` is never upgraded to a verdict.
-/
import Athanor.Core.Epistemic

namespace Athanor.Logic

/-- Arithmetic terms over natural numbers. Variable indices refer to an
    environment `Nat → Nat`. -/
inductive Term where
  | var : Nat → Term
  | lit : Nat → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | pow : Term → Nat → Term
  | mod : Term → Term → Term
  | div : Term → Term → Term
  | sub : Term → Term → Term
  deriving Repr, DecidableEq, Inhabited

/-- Total evaluation. Division and subtraction are truncated, division by zero
    is `0` and modulo by zero is the dividend, matching `Nat` semantics. -/
def Term.eval (env : Nat → Nat) : Term → Nat
  | .var i => env i
  | .lit n => n
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .pow a k => a.eval env ^ k
  | .mod a b => a.eval env % b.eval env
  | .div a b => a.eval env / b.eval env
  | .sub a b => a.eval env - b.eval env

/-- Environment update. -/
def setVar (env : Nat → Nat) (x v : Nat) : Nat → Nat :=
  fun i => if i = x then v else env i

@[simp] theorem setVar_same (env : Nat → Nat) (x v : Nat) : setVar env x v x = v := by
  simp [setVar]

theorem setVar_other (env : Nat → Nat) (x v i : Nat) (h : i ≠ x) :
    setVar env x v i = env i := by
  simp [setVar, h]

/-- Mathematical primality: `n ≥ 2` and no divisor in `[2, n)`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ m, 2 ≤ m → m < n → ¬ m ∣ n

/-- Executable primality test by trial division over `[0, n)`. -/
def isPrimeB (n : Nat) : Bool :=
  decide (2 ≤ n) &&
    (List.range n).all (fun m => decide (m < 2) || decide (n % m ≠ 0))

/-- The executable primality test agrees with the mathematical predicate.
    This is the bridge that lets `decide` certify concrete primes and
    composites in the kernel. -/
theorem isPrimeB_spec (n : Nat) : isPrimeB n = true ↔ IsPrime n := by
  unfold isPrimeB IsPrime
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨of_decide_eq_true h2, ?_⟩
    intro m hm2 hmn hdvd
    have hmem : m ∈ List.range n := by
      rw [List.mem_range]; exact hmn
    have hm := hall m hmem
    rw [Bool.or_eq_true] at hm
    rcases hm with hlt | hmod
    · exact absurd (of_decide_eq_true hlt) (by omega)
    · exact (of_decide_eq_true hmod) (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, hprime⟩
    refine ⟨decide_eq_true h2, ?_⟩
    intro m hmem
    rw [List.mem_range] at hmem
    rw [Bool.or_eq_true]
    by_cases hlt : m < 2
    · left; exact decide_eq_true hlt
    · right
      apply decide_eq_true
      intro hmod
      exact hprime m (by omega) hmem (Nat.dvd_iff_mod_eq_zero.mpr hmod)

/-- Decidability of primality, transported from the executable test. -/
instance (n : Nat) : Decidable (IsPrime n) :=
  decidable_of_iff (isPrimeB n = true) (isPrimeB_spec n)

/-- Formulas of the shared ATHANOR language. Bounded quantifiers carry an
    explicit variable index, lower bound and window length. -/
inductive Formula where
  | tru
  | fls
  | eq : Term → Term → Formula
  | le : Term → Term → Formula
  | lt : Term → Term → Formula
  | dvd : Term → Term → Formula
  | prime : Term → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | impl : Formula → Formula → Formula
  | iff : Formula → Formula → Formula
  | allBelow : Nat → Nat → Nat → Formula → Formula
  | existsBelow : Nat → Nat → Nat → Formula → Formula
  | allNat : Nat → Formula → Formula
  | existsNat : Nat → Formula → Formula
  deriving Repr, DecidableEq, Inhabited

/-- Semantics: when does a formula hold under an environment? -/
@[reducible] def holds (f : Formula) (env : Nat → Nat) : Prop :=
  match f with
  | .tru => True
  | .fls => False
  | .eq a b => a.eval env = b.eval env
  | .le a b => a.eval env ≤ b.eval env
  | .lt a b => a.eval env < b.eval env
  | .dvd a b => a.eval env ∣ b.eval env
  | .prime t => IsPrime (t.eval env)
  | .neg p => ¬ holds p env
  | .conj p q => holds p env ∧ holds q env
  | .disj p q => holds p env ∨ holds q env
  | .impl p q => holds p env → holds q env
  | .iff p q => holds p env ↔ holds q env
  | .allBelow x lo n p => ∀ k, lo ≤ k → k < lo + n → holds p (setVar env x k)
  | .existsBelow x lo n p => ∃ k, lo ≤ k ∧ k < lo + n ∧ holds p (setVar env x k)
  | .allNat x p => ∀ k, holds p (setVar env x k)
  | .existsNat x p => ∃ k, holds p (setVar env x k)

/-- Short-circuiting `all` over an optional predicate: `none` propagates. -/
def allOpt : List Nat → (Nat → Option Bool) → Option Bool
  | [], _ => some true
  | i :: is, f =>
    match f i with
    | some true => allOpt is f
    | some false => some false
    | none => none

/-- Short-circuiting `any` over an optional predicate: `none` propagates. -/
def anyOpt : List Nat → (Nat → Option Bool) → Option Bool
  | [], _ => some false
  | i :: is, f =>
    match f i with
    | some false => anyOpt is f
    | some true => some true
    | none => none

theorem allOpt_sound : ∀ (l : List Nat) (f : Nat → Option Bool),
    allOpt l f = some true → ∀ i, i ∈ l → f i = some true := by
  intro l
  induction l with
  | nil => intro f _ i hi; simp at hi
  | cons a as ih =>
    intro f h i hi
    cases hfa : f a with
    | none => simp [allOpt, hfa] at h
    | some b =>
      cases b
      · exact absurd h (by simp [allOpt, hfa])
      · have h' : allOpt as f = some true := by
          simpa [allOpt, hfa] using h
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hfa
        · exact ih f h' i hmem

theorem allOpt_false : ∀ (l : List Nat) (f : Nat → Option Bool),
    allOpt l f = some false → ∃ i, i ∈ l ∧ f i = some false := by
  intro l
  induction l with
  | nil => intro f h; simp [allOpt] at h
  | cons a as ih =>
    intro f h
    cases hfa : f a with
    | none => simp [allOpt, hfa] at h
    | some b =>
      cases b
      · exact ⟨a, List.mem_cons_self .., hfa⟩
      · obtain ⟨i, hi, hf⟩ := ih f (by simpa [allOpt, hfa] using h)
        exact ⟨i, List.mem_cons_of_mem a hi, hf⟩

theorem anyOpt_true : ∀ (l : List Nat) (f : Nat → Option Bool),
    anyOpt l f = some true → ∃ i, i ∈ l ∧ f i = some true := by
  intro l
  induction l with
  | nil => intro f h; simp [anyOpt] at h
  | cons a as ih =>
    intro f h
    cases hfa : f a with
    | none => simp [anyOpt, hfa] at h
    | some b =>
      cases b
      · obtain ⟨i, hi, hf⟩ := ih f (by simpa [anyOpt, hfa] using h)
        exact ⟨i, List.mem_cons_of_mem a hi, hf⟩
      · exact ⟨a, List.mem_cons_self .., hfa⟩

theorem anyOpt_false : ∀ (l : List Nat) (f : Nat → Option Bool),
    anyOpt l f = some false → ∀ i, i ∈ l → f i = some false := by
  intro l
  induction l with
  | nil => intro f _ i hi; simp at hi
  | cons a as ih =>
    intro f h i hi
    cases hfa : f a with
    | none => simp [anyOpt, hfa] at h
    | some b =>
      cases b
      · have h' : anyOpt as f = some false := by
          simpa [anyOpt, hfa] using h
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hfa
        · exact ih f h' i hmem
      · exact absurd h (by simp [anyOpt, hfa])

/-- Computational evaluator. `none` means "not decided by this evaluator". -/
def evalB (f : Formula) (env : Nat → Nat) : Option Bool :=
  match f with
  | .tru => some true
  | .fls => some false
  | .eq a b => some (decide (a.eval env = b.eval env))
  | .le a b => some (decide (a.eval env ≤ b.eval env))
  | .lt a b => some (decide (a.eval env < b.eval env))
  | .dvd a b => some (decide (a.eval env ∣ b.eval env))
  | .prime t => some (isPrimeB (t.eval env))
  | .neg p => (evalB p env).map (!·)
  | .conj p q =>
    match evalB p env with
    | none => none
    | some true => evalB q env
    | some false => some false
  | .disj p q =>
    match evalB p env with
    | none => none
    | some true => some true
    | some false => evalB q env
  | .impl p q =>
    match evalB p env with
    | none => none
    | some false => some true
    | some true => evalB q env
  | .iff p q =>
    match evalB p env, evalB q env with
    | some a, some b => some (a == b)
    | _, _ => none
  | .allBelow x lo n p =>
    allOpt (List.range n) (fun i => evalB p (setVar env x (lo + i)))
  | .existsBelow x lo n p =>
    anyOpt (List.range n) (fun i => evalB p (setVar env x (lo + i)))
  | .allNat _ _ => none
  | .existsNat _ _ => none

/-- **Soundness and falsity soundness of the computational evaluator.**

    If `evalB` returns `true`, the formula holds in the mathematical semantics;
    if it returns `false`, the formula does not hold. Therefore a bounded
    enumeration can only ever *refute* or *confirm instances*; it can never
    establish an unbounded universal statement, because `allNat` evaluates to
    `none`. -/
theorem evalB_correct (f : Formula) (env : Nat → Nat) :
    (evalB f env = some true → holds f env) ∧
    (evalB f env = some false → ¬ holds f env) := by
  induction f generalizing env with
  | tru => exact ⟨fun _ => trivial, by simp [evalB]⟩
  | fls => exact ⟨by simp [evalB], fun _ h => h⟩
  | eq a b =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [evalB, Option.some.injEq] at h
      exact of_decide_eq_true h
    · simp only [evalB, Option.some.injEq] at h
      exact decide_eq_false_iff_not.mp h
  | le a b =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [evalB, Option.some.injEq] at h
      exact of_decide_eq_true h
    · simp only [evalB, Option.some.injEq] at h
      exact decide_eq_false_iff_not.mp h
  | lt a b =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [evalB, Option.some.injEq] at h
      exact of_decide_eq_true h
    · simp only [evalB, Option.some.injEq] at h
      exact decide_eq_false_iff_not.mp h
  | dvd a b =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [evalB, Option.some.injEq] at h
      exact of_decide_eq_true h
    · simp only [evalB, Option.some.injEq] at h
      exact decide_eq_false_iff_not.mp h
  | prime t =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [evalB, Option.some.injEq] at h
      exact (isPrimeB_spec _).mp h
    · simp only [evalB, Option.some.injEq] at h
      intro hq
      have h1 := (isPrimeB_spec _).mpr hq
      rw [h1] at h
      exact absurd h (by simp)
  | neg p ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · exact (ih env).2 hp
        · simp [evalB, hp] at h
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · simp [evalB, hp] at h
        · intro hnp
          exact hnp ((ih env).1 hp)
  | conj p q ihp ihq =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · exact absurd h (by simp [evalB, hp])
        · have hq : evalB q env = some true := by simpa [evalB, hp] using h
          exact ⟨(ihp env).1 hp, (ihq env).1 hq⟩
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · exact fun hc => (ihp env).2 hp hc.1
        · have hq : evalB q env = some false := by simpa [evalB, hp] using h
          exact fun hc => (ihq env).2 hq hc.2
  | disj p q ihp ihq =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · have hq : evalB q env = some true := by simpa [evalB, hp] using h
          exact Or.inr ((ihq env).1 hq)
        · exact Or.inl ((ihp env).1 hp)
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · have hq : evalB q env = some false := by simpa [evalB, hp] using h
          exact fun hc => hc.elim ((ihp env).2 hp) ((ihq env).2 hq)
        · exact absurd h (by simp [evalB, hp])
  | impl p q ihp ihq =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · intro hpp
          exact absurd hpp ((ihp env).2 hp)
        · have hq : evalB q env = some true := by simpa [evalB, hp] using h
          exact fun _ => (ihq env).1 hq
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · exact absurd h (by simp [evalB, hp])
        · have hq : evalB q env = some false := by simpa [evalB, hp] using h
          exact fun himp => (ihq env).2 hq (himp ((ihp env).1 hp))
  | iff p q ihp ihq =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · cases hq : evalB q env with
          | none => simp [evalB, hp, hq] at h
          | some c =>
            cases c
            · exact ⟨fun hp' => absurd hp' ((ihp env).2 hp),
                     fun hq' => absurd hq' ((ihq env).2 hq)⟩
            · exact absurd h (by simp [evalB, hp, hq])
        · cases hq : evalB q env with
          | none => simp [evalB, hp, hq] at h
          | some c =>
            cases c
            · exact absurd h (by simp [evalB, hp, hq])
            · exact ⟨fun _ => (ihq env).1 hq, fun _ => (ihp env).1 hp⟩
    · cases hp : evalB p env with
      | none => simp [evalB, hp] at h
      | some b =>
        cases b
        · cases hq : evalB q env with
          | none => simp [evalB, hp, hq] at h
          | some c =>
            cases c
            · exact absurd h (by simp [evalB, hp, hq])
            · exact fun hiff => (ihp env).2 hp (hiff.mpr ((ihq env).1 hq))
        · cases hq : evalB q env with
          | none => simp [evalB, hp, hq] at h
          | some c =>
            cases c
            · exact fun hiff => (ihq env).2 hq (hiff.mp ((ihp env).1 hp))
            · exact absurd h (by simp [evalB, hp, hq])
  | allBelow x lo n p ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · intro k hlo hk
      have hmem : k - lo ∈ List.range n := by
        rw [List.mem_range]; omega
      have hall := allOpt_sound _ _ h (k - lo) hmem
      have hk' : lo + (k - lo) = k := Nat.add_sub_cancel' hlo
      rw [← hk']
      exact (ih (setVar env x (lo + (k - lo)))).1 hall
    · intro hh
      obtain ⟨i, hi, hfalse⟩ := allOpt_false _ _ h
      have hlt : i < n := by rwa [List.mem_range] at hi
      exact (ih (setVar env x (lo + i))).2 hfalse
        (hh (lo + i) (Nat.le_add_right _ _) (by omega))
  | existsBelow x lo n p ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, hi, htrue⟩ := anyOpt_true _ _ h
      have hlt : i < n := by rwa [List.mem_range] at hi
      exact ⟨lo + i, Nat.le_add_right _ _, by omega,
             (ih (setVar env x (lo + i))).1 htrue⟩
    · intro hh
      obtain ⟨k, hlo, hk, hholds⟩ := hh
      have hmem : k - lo ∈ List.range n := by
        rw [List.mem_range]; omega
      have hfalse := anyOpt_false _ _ h (k - lo) hmem
      have hk' : lo + (k - lo) = k := Nat.add_sub_cancel' hlo
      rw [← hk'] at hholds
      exact (ih (setVar env x (lo + (k - lo)))).2 hfalse hholds
  | allNat x p ih =>
    exact ⟨fun h => by simp [evalB] at h, fun h => by simp [evalB] at h⟩
  | existsNat x p ih =>
    exact ⟨fun h => by simp [evalB] at h, fun h => by simp [evalB] at h⟩

/-- Corollary: a `true` verdict from the computational evaluator is a
    mathematical fact. -/
theorem evalB_true_iff_holds (f : Formula) (env : Nat → Nat)
    (h : evalB f env = some true) : holds f env :=
  (evalB_correct f env).1 h

/-- Corollary: a `false` verdict from the computational evaluator is a genuine
    refutation of the instance. -/
theorem evalB_false_iff_not_holds (f : Formula) (env : Nat → Nat)
    (h : evalB f env = some false) : ¬ holds f env :=
  (evalB_correct f env).2 h

end Athanor.Logic
