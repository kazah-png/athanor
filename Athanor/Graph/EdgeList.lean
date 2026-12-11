/-
  ATHANOR — Autonomous Scientific Discovery Engine

  Graph theory, first formalisation: finite multigraphs as edge lists.

  A graph on vertices `0 … n-1` is a list of ordered pairs. Loops `(v, v)`
  contribute 2 to the degree of `v`, as in the standard convention, so the
  handshake lemma holds for multigraphs with loops.

  Everything here is proved by the Lean kernel from Lean core only; no axioms
  beyond the standard ones are introduced, no `sorry`.
-/
namespace Athanor.Graph

/-- An edge between two vertex indices. -/
abbrev Edge := Nat × Nat

/-- A finite multigraph given by its edge list. -/
abbrev EdgeList := List Edge

/-- Indicator as a natural number. -/
def ind (p : Bool) : Nat := if p then 1 else 0

/-- Degree of `v`: number of edge endpoints equal to `v` (loops count twice). -/
def degree : EdgeList → Nat → Nat
  | [], _ => 0
  | e :: g, v => degree g v + ind (e.1 == v) + ind (e.2 == v)

/-- Sum of the degrees of the vertices `0 … n-1`. -/
def degreeSum (g : EdgeList) : Nat → Nat
  | 0 => 0
  | n + 1 => degreeSum g n + degree g n

/-- Every endpoint is a vertex index below `n`. -/
def WellFormed (g : EdgeList) (n : Nat) : Prop :=
  ∀ e ∈ g, e.1 < n ∧ e.2 < n

/-- Decidable check of `WellFormed`, used by the experiment layer. -/
def wellFormedB (g : EdgeList) (n : Nat) : Bool :=
  g.all fun e => decide (e.1 < n) && decide (e.2 < n)

/-- How many vertices in `0 … n-1` equal `a`. -/
def hits (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => hits a n + ind (a == n)

theorem hits_eq (a : Nat) : ∀ n, hits a n = if a < n then 1 else 0 := by
  intro n
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    simp only [hits, ih, ind]
    by_cases h1 : a < n
    · have : a ≠ n := by omega
      simp [h1, this]
      omega
    · by_cases h2 : a = n
      · subst h2; simp
      · have : ¬ a < n + 1 := by omega
        simp [h1, h2, this]

theorem degreeSum_nil (n : Nat) : degreeSum [] n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [degreeSum, ih, degree]

theorem degreeSum_cons (e : Edge) (g : EdgeList) :
    ∀ n, degreeSum (e :: g) n = degreeSum g n + hits e.1 n + hits e.2 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [degreeSum, degree, hits, ih]
    omega

/-- **Handshake lemma.** In a well-formed edge list on `n` vertices, the sum of
degrees equals twice the number of edges. -/
theorem handshake (g : EdgeList) (n : Nat) (hg : WellFormed g n) :
    degreeSum g n = 2 * g.length := by
  induction g with
  | nil => simp [degreeSum_nil]
  | cons e g ih =>
    have he := hg e (List.mem_cons_self ..)
    have hrest : WellFormed g n := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    rw [degreeSum_cons, ih hrest, hits_eq, hits_eq]
    simp [he.1, he.2, List.length_cons]
    omega

/-- Corollary: the degree sum of a well-formed graph is even. -/
theorem degreeSum_even (g : EdgeList) (n : Nat) (hg : WellFormed g n) :
    degreeSum g n % 2 = 0 := by
  rw [handshake g n hg]
  omega

theorem wellFormedB_spec (g : EdgeList) (n : Nat) :
    wellFormedB g n = true ↔ WellFormed g n := by
  simp [wellFormedB, WellFormed, List.all_eq_true]

/-- Number of loops `(v, v)`. -/
def loopCount : EdgeList → Nat
  | [] => 0
  | e :: g => loopCount g + ind (e.1 == e.2)

/-- Number of vertices in `0 … n-1` with odd degree. -/
def oddCount (g : EdgeList) : Nat → Nat
  | 0 => 0
  | n + 1 => oddCount g n + ind (degree g n % 2 == 1)

/-- Parity bridge (hand-written library lemma): the number of odd-degree
vertices has the same parity as the degree sum. It says nothing about the
value of either quantity; combining it with other facts is left to search. -/
theorem oddCount_parity (g : EdgeList) :
    ∀ n, oddCount g n % 2 = degreeSum g n % 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [oddCount, degreeSum, ind]
    by_cases h : degree g n % 2 = 1
    · simp [h]
      omega
    · simp [h]
      omega

/-- Loops are edges. -/
theorem loopCount_le_length : ∀ g : EdgeList, loopCount g ≤ g.length := by
  intro g
  induction g with
  | nil => simp [loopCount]
  | cons e g ih =>
    simp only [loopCount, ind, List.length_cons]
    split <;> omega

/-- Concrete check by evaluation: a triangle with a loop on vertex 0. -/
example : degreeSum [(0, 1), (1, 2), (2, 0), (0, 0)] 3 = 8 := by decide

end Athanor.Graph
