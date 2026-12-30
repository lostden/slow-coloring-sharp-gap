module
public import Crest.Opening
public import Mathlib.Order.Interval.Finset.Nat

/-! Transfer between complete bipartite graphs of prescribed sizes. -/
@[expose] public section
namespace Crest
open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}
  {A B X Y : Finset V} {U T : Finset W} {n m k x y : ℕ}

omit [DecidableEq V] in
lemma Bip.swap (g : Bip G A B) : Bip G B A :=
  ⟨⟨g.apart.symm,g.left,fun _ j _ i => G.symm (g.edges i j)⟩,g.right⟩

lemma Bip.transport (g : Bip G A B) (h : Bip H U T) (a : A.card ≤ U.card)
    (b : B.card ≤ T.card) (w : Win G (A ∪ B) k) : Win H (U ∪ T) k := by
  generalize e : A.card + B.card = n
  induction n using Nat.strong_induction_on generalizing A B U T k with
  | h n ih =>
    by_cases p : k = 0
    · rw [p]
      exact .zero _
    obtain ⟨X,i,Y,j,r,s,l,t⟩ := g.opening (by omega) w
    obtain ⟨R,u,er⟩ := exists_subset_card_eq (s := U) ((card_le_card i).trans a)
    obtain ⟨S,v,es⟩ := exists_subset_card_eq (s := T) ((card_le_card j).trans b)
    have := card_pos.mpr r
    have := card_pos.mpr s
    have := card_split i
    have := card_split j
    have := card_split u
    have := card_split v
    refine h.mark u v (card_pos.mp (by omega)) ?_ ?_
    · rw [er]
      exact ih _ (by show A.card + (B \ Y).card < n; omega)
        (g.sub (by rfl) sdiff_subset) (h.sub (by rfl) sdiff_subset) a (by omega) l rfl
    · rw [es]
      exact ih _ (by show (A \ X).card + B.card < n; omega)
        (g.sub sdiff_subset (by rfl)) (h.sub sdiff_subset (by rfl)) (by omega) b t rfl

/-- The graph with its first x vertices on the left. -/
def model (x : ℕ) : Graph ℕ where
  Adj i j := ¬ (i < x ↔ j < x)
  symm := fun h k => h k.symm
  loop := fun _ h => h Iff.rfl

def rightPart (x y : ℕ) : Finset ℕ := Ico x (x+y)

lemma right_size (x y : ℕ) : (rightPart x y).card = y := by
  simp [rightPart]

lemma model_bip (x y : ℕ) : Bip (model x) (range x) (rightPart x y) := by
  constructor
  · constructor
    · simp only [disjoint_left,mem_range,rightPart,mem_Ico]
      intros
      omega
    · intro i a j b
      have u := (mem_Ico.mp a).1
      have v := (mem_Ico.mp b).1
      change ¬ ¬ (i < x ↔ j < x)
      omega
    · intro i a j b
      have u := mem_range.mp a
      have v := (mem_Ico.mp b).1
      change ¬ (i < x ↔ j < x)
      omega
  · intro i a j b
    have u := mem_range.mp a
    have v := mem_range.mp b
    change ¬ ¬ (i < x ↔ j < x)
    omega

noncomputable def score (x y : ℕ) : ℕ :=
  Classical.epsilon (Exact (model x) (range x ∪ rightPart x y))

theorem model_value (x y : ℕ) :
    Exact (model x) (range x ∪ rightPart x y) (score x y) :=
  Classical.epsilon_spec (exists_score (model x) (range x ∪ rightPart x y)).exists

noncomputable def F (x y : ℕ) : ℕ := score x y - (x+y)

lemma model_win (x y : ℕ) :
    Win (model x) (range x ∪ rightPart x y) (F x y) ∧
    score x y = x+y+F x y := by
  obtain ⟨k,h,w⟩ := (model_value x y).2
  rw [card_union_of_disjoint (model_bip x y).apart,card_range,right_size] at h
  have l : F x y = k := by unfold F; omega
  rw [l]
  exact ⟨w,h.symm⟩

end Crest
