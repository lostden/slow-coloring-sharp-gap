module
public import Crest.Game

/-! The operational definition agrees with the max-min recursion for total score. -/
@[expose] public section
namespace Crest
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Exact (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  Price G S b ∧ ∃ z, S.card + z = b ∧ Win G S z

theorem exists_score (G : Graph V) (S : Finset V) : ∃! b, Exact G S b := by
  classical
  let R := (range (tri S.card + 1)).filter (Win G S)
  have ne : R.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),.zero _⟩⟩
  let m := R.max' ne
  have w : Win G S m := (mem_filter.mp (R.max'_mem ne)).2
  have p : Price G S (S.card + m) := by
    intro j a
    have h := Price.clique G S j a
    have t : j ∈ R := mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩
    exact Nat.add_le_add_left (R.le_max' j t) _
  refine ⟨S.card+m,⟨p,m,rfl,w⟩,?_⟩
  rintro y ⟨a,i,rfl,h⟩
  exact Nat.le_antisymm (p i h) (a m w)

theorem recurrence (r : S.Nonempty) :
    Exact G S b ↔
    (∀ M ⊆ S, M.Nonempty → ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧
      ∃ v, Exact G (S \ I) v ∧ M.card + v ≤ b) ∧
    (∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ v, Exact G (S \ I) v ∧ b ≤ M.card + v) := by
  constructor
  · rintro ⟨p,n,e,u⟩
    constructor
    · intro M m q
      obtain ⟨I,i,j,g,v,r',l⟩ := p.answer m q
      obtain ⟨z,ez,_⟩ := exists_score G (S \ I)
      obtain ⟨k,d,w⟩ := ez.2
      have := r' _ w
      exact ⟨I,i,j,g,z,ez,by omega⟩
    · cases u with
      | zero =>
        refine ⟨_,by rfl,r,?_⟩
        intro I _ _ _
        obtain ⟨z,k,_⟩ := exists_score G (S \ I)
        exact ⟨z,k,by omega⟩
      | @play S M n s ne t =>
        refine ⟨M,s,ne,?_⟩
        intro I i j g
        obtain ⟨v,h,_⟩ := exists_score G (S \ I)
        have z := h.1 _ (t _ i j g)
        have := card_split (i.trans s)
        exact ⟨v,h,by omega⟩
  · rintro ⟨a,M,s,m,l⟩
    obtain ⟨_,_,_,_,_,_,c⟩ := a S (by rfl) r
    refine ⟨Price.play (by omega) ?_,b-S.card,by omega,Win.mark s m ?_⟩
    · intro A u v
      obtain ⟨I,i,j,g,k,y,w⟩ := a _ u v
      exact ⟨I,i,j,g,k,y.1,w⟩
    · intro I i j g
      obtain ⟨v,⟨_,n,e,t⟩,z⟩ := l _ i j g
      have := card_split (i.trans s)
      exact ⟨n,by omega,t⟩

end Crest
