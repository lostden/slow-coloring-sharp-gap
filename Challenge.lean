module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Statement file. Win measures guaranteed excess. Exact and score give
total score, with both zero-sized parts and the empty position allowed. -/
@[expose] public section
namespace Crest
open Finset Filter Topology

section
structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I : Finset V} {n m : ℕ}

def Free (G : Graph V) (I : Finset V) : Prop := ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ¬G.Adj x y

/-- A finite Lister strategy guaranteeing at least the indicated excess. -/
inductive Win (G : Graph V) : Finset V → ℕ → Prop
  | zero (S : Finset V) : Win G S 0
  | play {S M : Finset V} {n : ℕ} (sub : M ⊆ S) (ne : M.Nonempty)
      (next : ∀ I ⊆ M, I.Nonempty → Free G I →
        Win G (S \ I) (n + I.card - M.card)) :
      Win G S n

def Price (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  ∀ k, Win G S k → S.card + k ≤ b
end

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Exact (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  Price G S b ∧ ∃ z, S.card + z = b ∧ Win G S z

theorem exists_score (G : Graph V) (S : Finset V) : ∃! b, Exact G S b := by
  sorry

theorem recurrence (r : S.Nonempty) :
    Exact G S b ↔
    (∀ M ⊆ S, M.Nonempty → ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧
      ∃ v, Exact G (S \ I) v ∧ M.card + v ≤ b) ∧
    (∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ v, Exact G (S \ I) v ∧ b ≤ M.card + v) := by
  sorry
end

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I X Y : Finset V}
  {n m j k r t a b : ℕ}

structure Join (G : Graph V) (A B : Finset V) : Prop where
  apart : Disjoint A B
  right : Free G B
  edges : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → G.Adj x y

structure Bip (G : Graph V) (A B : Finset V) : Prop extends Join G A B where
  left : Free G A
end

def model (x : ℕ) : Graph ℕ where
  Adj i j := ¬ (i < x ↔ j < x)
  symm := fun h k => h k.symm
  loop := fun _ h => h Iff.rfl

def rightPart (x y : ℕ) : Finset ℕ := Ico x (x+y)

noncomputable def score (x y : ℕ) : ℕ :=
  Classical.epsilon (Exact (model x) (range x ∪ rightPart x y))

theorem model_value (x y : ℕ) :
    Exact (model x) (range x ∪ rightPart x y) (score x y) := by
  sorry

noncomputable def F (x y : ℕ) : ℕ := score x y - (x+y)

noncomputable def D (x y : ℕ) : ℝ := (x:ℝ) + y - F x y

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B : Finset V}
  {u v i j k x y : ℕ}

theorem Bip.exact (g : Bip G A B) : Exact G (A ∪ B) (score A.card B.card) := by
  sorry

theorem opening (p : 0 < F x y) :
    ∃ u v, 0 < u ∧ u ≤ x ∧ 0 < v ∧ v ≤ y ∧
      F x y ≤ F (x-u) y + v ∧ F x y ≤ F x (y-v) + u := by
  sorry

theorem bid (hu : 0 < u) (ux : u ≤ x) (vy : v ≤ y)
    (h : k ≤ F (x-u) y + v) (t : k ≤ F x (y-v) + u) : k ≤ F x y := by
  sorry
end

section
variable {x y : ℕ}

theorem big_gain (h : y ≤ x) : F (x+1) y ≤ F x y + 1 := by
  sorry

theorem small_gain (h : y < x) : F x y + 1 ≤ F x (y+1) := by
  sorry

theorem balance (h : y < x) : F (x+1) y ≤ F x (y+1) := by
  sorry

theorem peak (x y : ℕ) : score x y ≤ score ((x+y+1)/2) ((x+y)/2) := by
  sorry
end

section
variable {V : Type*} [DecidableEq V] {G H : Graph V} {A B S : Finset V}
  {x y n m k : ℕ}

theorem bipartite_max (e : Disjoint A B) (a : Free G A) (b : Free G B)
    (s : Exact G (A ∪ B) n) (c : (A ∪ B).card = m) :
    n ≤ score ((m+1)/2) (m/2) := by
  sorry

theorem peak_even (x : ℕ) : score (x+1) (x+1) = score (x+1) x + 2 := by
  sorry

theorem terrace (h : y ≤ x) (d : D y y = D x x) : D x (y-1) = D x x := by
  sorry

theorem square (h : y ≤ x) : ((x:ℝ)-y)^2 ≤ 4*x*D x y := by
  sorry

theorem sharp_limit :
    Tendsto (fun n : ℕ => (4*(n:ℝ)-score n n)^3 / (n*(Real.log n)^2))
      atTop (𝓝 (1/3 : ℝ)) := by
  sorry
end

def Isolated (n : ℕ) : Prop :=
  ∀ x y : ℕ, x+y=2*n → score x y = score n n → x=y

theorem isolated_iff (n : ℕ) : Isolated n ↔ D n n < D (n+1) (n+1) := by
  sorry

noncomputable def uniqueOrders (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter Isolated

theorem count_identity (N : ℕ) :
    (uniqueOrders N).card + score N N = 4*N := by
  sorry

theorem unique_limit :
    Tendsto (fun n : ℕ => ((uniqueOrders n).card:ℝ)^3 / (n*(Real.log n)^2))
      atTop (𝓝 (1/3 : ℝ)) := by
  sorry

noncomputable def exceptions (B N : ℕ) : Finset ℕ :=
  (range N).filter fun i => score (i+2*B) i ≠ score (i+B) (i+B)

section
variable {i j m n B : ℕ}

theorem all_tied (s : score (i+2*B) i = score (i+B) (i+B)) (p : j ≤ B) :
    score (i+B+j) (i+B-j) = score (i+B) (i+B) := by
  sorry

theorem exception_bound (B N : ℕ) :
    ((exceptions B N).card:ℝ) ≤ 2*B*D (N+2*B) (N+2*B) := by
  sorry

theorem tie_density (B : ℕ) :
    Tendsto (fun N : ℕ => ((exceptions B N).card:ℝ) / N) atTop (𝓝 0) := by
  sorry
end
end Crest
