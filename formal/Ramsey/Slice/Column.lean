module
public import Ramsey.Slice.Symplectic
public import Ramsey.Slice.Mask

/-! # Planted cliques on equal column labels -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset Module
namespace Ramsey.Slice
open Parity (K)

variable {J X D R : Type}

def Hom {V : Type} (E : Rel V) (S : Finset V) (b : Bool) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (E u v ↔ b = true)

structure Column (J X A : Type) (l : ℕ) where
  E : Rel (J × X)
  symm : ∀ ⦃u v⦄, E u v → E v u
  loop : ∀ u, ¬E u u
  same : ∀ x, Accept E (fun _ => x)
  small : ∀ S b, Hom E S b → S.card < l
  p : J → A → X → K
  linear : LinearLinks E p

def vector (q : J × X → Vec D) (j : J) (a : Bool × D) (x : X) : K :=
  if a.1 then (q (j,x)).2 a.2 else (q (j,x)).1 a.2

variable [Fintype D]

def meet (q : J × X → Vec D) (u v : J × X) := form D (q u) (q v) = 1

/-- Membership in the span of the generators, with no constant added. -/
def PureLinks {A : Type} (E : Rel (J × X)) (p : J → A → X → K) : Prop :=
  ∀ j v, (fun z => if E (j,z) v then 1 else (0:K)) ∈
    Submodule.span K (Set.range (p j))

theorem pure_linear (q : J × X → Vec D) : PureLinks (meet q) (vector q) := by
  intro j v
  have he : (fun z => if meet q (j,z) v then (1:K) else 0) =
      ∑ i : D, ((q v).2 i • vector q j (false,i) + (q v).1 i • vector q j (true,i)) := by
    funext z
    rw [Finset.sum_apply]
    have hz : (if meet q (j,z) v then (1:K) else 0) = form D (q (j,z)) (q v) := by
      split
      next h => exact Eq.symm h
      next h => exact (show ∀ x : K, x ≠ 1 → 0=x by decide) _ h
    rw [hz,form_def]
    exact sum_congr rfl fun i _ => by simp [vector,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun _ _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

theorem linear (q : J × X → Vec D) : LinearLinks (meet q) (vector q) := by
  intro j v
  refine (Submodule.span_le.mpr ?_) (pure_linear q j v)
  rintro _ ⟨i,rfl⟩
  exact word _ _

variable [LinearOrder J] [Fintype J] [Fintype R]

def tail (q : Vec (J ⊕ R)) : Vec R :=
  (q.1 ∘ Sum.inr,q.2 ∘ Sum.inr)

def headBit (q : J × X → Vec R) (j : J) (x : X) (i : J) : K :=
  if i < j then 1 - form R (q (i,x)) (q (j,x)) else 0

def plant (q : J × X → Vec R) (u : J × X) : Vec (J ⊕ R) :=
  (Sum.elim (Pi.single u.1 1) (q u).1,Sum.elim (headBit q u.1 u.2) (q u).2)

omit [Fintype J] in
theorem planted (q : J × X → Vec R) (u : J × X) : tail (plant q u) = q u := rfl

theorem planted_edge (q : J × X → Vec R) (x : X) (i j : J) (h : i < j) :
    meet (plant q) (i,x) (j,x) := by
  unfold meet
  rw [form_def,Fintype.sum_sum_type]
  have e : ∀ a b : J, (∑ k : J, (Pi.single a 1 : J → K) k * headBit q b x k) =
      headBit q b x a := by
    intro a b
    simp [Pi.single_apply]
  simp only [plant,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]
  rw [e,show (∑ k : J, headBit q i x k * (Pi.single j 1 : J → K) k) =
    headBit q i x j by simp [Pi.single_apply]]
  simp [headBit,h,not_lt.mpr h.le,form_def,sum_add_distrib]

theorem column_pure (q : J × X → Vec R) {l : ℕ}
    (h : 2*Fintype.card (J ⊕ R)+1 < l)
    (hr : ∀ (e : Fin l ↪ J × X) (z : Fin l → Vec (J ⊕ R)), tail ∘ z = q ∘ e →
      Fintype.card (J ⊕ R) < finrank K (Submodule.span K (Set.range z))) :
    ∃ C : Column J X (Bool × (J ⊕ R)) l, PureLinks C.E C.p := by
  let v := plant q
  have hs : ∀ ⦃a b⦄, meet v a b → meet v b a :=
    fun a b he => (flip (v b) (v a)).trans he
  refine ⟨⟨meet v,hs,fun a ha => zero_ne_one ((alt _).symm.trans ha),?_,?_,vector v,linear v⟩,pure_linear v⟩
  · intro x i j he
    rcases lt_or_gt_of_ne he with e|e
    · exact planted_edge q _ _ _ e
    exact hs (planted_edge q _ _ _ e)
  intro S b hb
  by_contra! hn
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α:=Fin l) (β:=↥S) (by simpa using hn)
  let e : Fin l ↪ J × X := f.trans (Function.Embedding.subtype _)
  let z := v ∘ e
  have he (i j) (hij : i ≠ j) : form (J ⊕ R) (z i) (z j) = 1 ↔ b = true :=
    hb _ (f i).property _ (f j).property (e.injective.ne hij)
  cases b
  · apply (hr e z (funext fun _ => planted q _)).not_ge
    exact isotropic z fun i j hij =>
      (show ∀ t : K, t ≠ 1 → t = 0 by decide) _ fun eq => Bool.false_ne_true ((he i j hij).mp eq)
  have h' := clique z (fun i j hij => (he i j hij).mpr rfl)
  rw [Fintype.card_fin] at h'
  exact h.not_ge h'

theorem column (q : J × X → Vec R) {l : ℕ}
    (h : 2*Fintype.card (J ⊕ R)+1 < l)
    (hr : ∀ (e : Fin l ↪ J × X) (z : Fin l → Vec (J ⊕ R)), tail ∘ z = q ∘ e →
      Fintype.card (J ⊕ R) < finrank K (Submodule.span K (Set.range z))) :
    Nonempty (Column J X (Bool × (J ⊕ R)) l) := by
  obtain ⟨C,_⟩ := column_pure q h hr
  exact ⟨C⟩

end Ramsey.Slice
