module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Tauto

/-! Finite positions in the slow-coloring game. The score here is the excess
over the number of vertices. Every vertex contributes once on its last turn. -/

@[expose] public section
namespace Crest

open Finset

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

lemma Win.down (h : Win G A n) (lt : m ≤ n) : Win G A m := by
  induction h generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact .zero _
  | play sub ne next ih =>
    apply Win.play sub ne
    intro I i d f
    exact ih I i d f (by omega)

lemma Win.mark (sub : M ⊆ S) (ne : M.Nonempty)
    (next : ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ k, n + I.card ≤ M.card + k ∧ Win G (S \ I) k) : Win G S n := by
  apply Win.play sub ne
  intro I i d f
  obtain ⟨k,hk,w⟩ := next I i d f
  exact w.down (by omega)

lemma Win.mono (h : Win G A n) (s : A ⊆ B) : Win G B n := by
  induction h generalizing B with
  | zero => exact .zero _
  | play sub ne next ih =>
    refine .play (sub.trans s) ne ?_
    intro I i d f
    exact ih I i d f (sdiff_subset_sdiff s (by rfl))

lemma card_split (u : A ⊆ B) : (B \ A).card + A.card = B.card :=
  card_sdiff_add_card_eq_card u

variable {x y z : V} {b p : ℕ}

def Price (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  ∀ k, Win G S k → S.card + k ≤ b

lemma Price.size (h : Price G S b) : S.card ≤ b := by simpa using h 0 (.zero _)

lemma Price.weaken (h : Price G S b) (a : b ≤ n) : Price G S n :=
  fun k w => le_trans (h k w) a

lemma Price.sub (h : Price G S b) (a : A ⊆ S) : Price G A b := by
  intro k w
  have := h k (w.mono a)
  have := card_le_card a
  omega

def Reply (G : Graph V) (S M : Finset V) (b : ℕ) : Prop :=
  ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ ∃ p, Price G (S \ I) p ∧ M.card + p ≤ b

lemma Price.play (size : S.card ≤ b)
    (next : ∀ M ⊆ S, M.Nonempty → Reply G S M b) : Price G S b := by
  intro k w
  cases w with
  | zero => omega
  | play ms ne move =>
    obtain ⟨I,i,t,f,p,q,l⟩ := next _ ms ne
    have u := q _ (move I i t f)
    have c := card_split (i.trans ms)
    omega

lemma Price.answer (h : Price G S b) (m : M ⊆ S) (ne : M.Nonempty) : Reply G S M b := by
  classical
  by_contra neg
  have z := h.size
  have v : Win G S (b-S.card+1) := by
    apply Win.mark m ne
    intro I i t f
    have c := card_split (i.trans m)
    have l := card_le_card m
    have no : ¬Price G (S \ I) (b-M.card) :=
      fun g => neg ⟨I,i,t,f,_,g,by omega⟩
    unfold Price at no
    push Not at no
    obtain ⟨a,w,u⟩ := no
    exact ⟨a,by omega,w⟩
  have := h _ v
  omega

lemma Reply.make (i : I ⊆ M) (e : I.Nonempty) (f : Free G I)
    (s : S \ I ⊆ A) (q : Price G A p) (a : M.card+p ≤ b) : Reply G S M b :=
  ⟨I,i,e,f,p,q.sub s,a⟩

omit [DecidableEq V] in
lemma Free.single (G : Graph V) (x : V) : Free G {x} := by
  intro a i c j
  rw [mem_singleton.mp i,mem_singleton.mp j]
  exact G.loop _

omit [DecidableEq V] in
lemma Free.sub (h : Free G A) (b : B ⊆ A) : Free G B :=
  fun _ i _ j => h (b i) (b j)

lemma Free.add (h : Free G A) (e : ∀ v ∈ A, ¬G.Adj x v) : Free G (insert x A) := by
  intro u i v j g
  rcases mem_insert.mp i with rfl|a <;> rcases mem_insert.mp j with eq|b
  · subst v; exact G.loop _ g
  · exact e _ b g
  · subst v; exact e _ a (G.symm g)
  · exact h a b g

lemma Price.free (h : Free G S) : Price G S S.card := by
  intro k w
  induction w with
  | zero => omega
  | @play S M n a m next ih =>
    have v := ih M (by rfl) m (h.sub a) (h.sub sdiff_subset)
    omega


def tri : ℕ → ℕ
  | 0 => 0
  | i+1 => tri i + (i+1)

@[simp] lemma tri_zero : tri 0 = 0 := rfl
lemma tri_succ (i : ℕ) : tri (i+1) = tri i + (i+1) := rfl

lemma le_tri (n : ℕ) : n ≤ tri n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ i => rw [tri_succ]; omega

lemma tri_mono (e : n ≤ m) : tri n ≤ tri m := by
  induction e with
  | refl => exact le_rfl
  | step _ ih => rw [tri_succ]; omega

lemma Price.clique (G : Graph V) (S : Finset V) : Price G S (tri S.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    apply Price.play (le_tri _)
    intro M m p
    obtain ⟨x,u⟩ := p
    have a := m u
    have z := card_le_card m
    have w := card_erase_add_one a
    apply Reply.make (singleton_subset_iff.mpr u) (singleton_nonempty x) (Free.single _ _)
      (by rw [sdiff_singleton_eq_erase]) (ih _ (erase_ssubset a))
    conv => rhs; rw [← w,tri_succ]
    omega

end Crest
