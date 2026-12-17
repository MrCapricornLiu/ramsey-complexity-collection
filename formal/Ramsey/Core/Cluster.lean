module
public import Ramsey.GraphModel

@[expose] public section

/-! # A homogeneous set of labels of low total cost

A two-color greedy argument suffices, for every graph. Charge both
endpoints of every selected clause before choosing the color.
-/

noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Core

variable {V : Type} {g : BitsGraph V}

def Mono (g : BitsGraph V) (c : Bool) (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → edge g x y = c

private theorem grow {c : Bool} {C : Finset V} (h : Mono g c C)
    {x : V} (hx : ∀ y ∈ C, edge g x y = c) : Mono g c (insert x C) := by
  intro u hu v hv hne
  rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
  · contradiction
  · exact hx v hv'
  · have e : edge g u v = edge g v u := by unfold edge; cases g u v <;> cases g v u <;> rfl
    exact e.trans (hx u hu')
  · exact h u hu' v hv' hne

private theorem split (g : BitsGraph V) (s : Finset V) (k : ℕ) (hs : 2^k ≤ s.card+1) :
    ∃ A ⊆ s, ∃ B ⊆ s, Mono g true A ∧ Mono g false B ∧ k ≤ A.card + B.card := by
  induction k generalizing s with
  | zero => exact ⟨∅,empty_subset _,∅,empty_subset _,by simp [Mono]⟩
  | succ k ih =>
    rw [pow_succ] at hs
    have hpos : 0 < 2^k := by positivity
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    let t := s.erase x
    let f (y : V) := edge g x y = true
    let L := t.filter f
    let R := t.filter (fun y => ¬ f y)
    have e : L.card + R.card = t.card := card_filter_add_card_filter_not f
    have ht : t.card + 1 = s.card := card_erase_add_one hx
    have hl : L ⊆ t := filter_subset _ _
    have hr : R ⊆ t := filter_subset _ _
    have hts : t ⊆ s := erase_subset _ _
    by_cases h : 2^k ≤ L.card+1
    · obtain ⟨A,ha,B,hb,ha',hb',h'⟩ := ih L h
      have hn : x ∉ A := fun hv => (mem_erase.mp (hl (ha hv))).1 rfl
      refine ⟨insert x A,insert_subset hx (ha.trans (hl.trans hts)),
        B,hb.trans (hl.trans hts),grow ha' (fun y hy => (mem_filter.mp (ha hy)).2),hb',?_⟩
      rw [card_insert_of_notMem hn]
      omega
    · obtain ⟨A,ha,B,hb,ha',hb',h'⟩ := ih R (by omega)
      have hn : x ∉ B := fun hv => (mem_erase.mp (hr (hb hv))).1 rfl
      refine ⟨A,ha.trans (hr.trans hts),insert x B,
        insert_subset hx (hb.trans (hr.trans hts)),ha',grow hb' ?_,?_⟩
      · intro y hy
        exact Bool.eq_false_iff.mpr ((mem_filter.mp (hb hy)).2)
      · rw [card_insert_of_notMem hn]
        omega

/-- At least half the labels cost at most twice the average. Take a
monochromatic set from those labels. -/
theorem cluster [Fintype V] (g : BitsGraph V) (m : ℕ) (hm : 4 ≤ m)
    (hv : Fintype.card V = 2^m) (w : V → ℕ) :
    ∃ c C, Mono g c C ∧ m ≤ 4 * C.card ∧
      ∀ v ∈ C, Fintype.card V * w v ≤ 2 * ∑ x, w x := by
  let N := Fintype.card V
  let W := ∑ x, w x
  let f := fun x => N * w x ≤ 2*W
  let S := univ.filter f
  let T := univ.filter fun x => ¬ f x
  have e : S.card + T.card = N := (card_filter_add_card_filter_not f).trans card_univ
  have h : N ≤ 2*S.card := by
    by_contra! h
    have hpos : T.Nonempty := card_pos.mp (by omega)
    have hlt : T.card * (2*W) < N*W := calc
      _ = ∑ _x ∈ T, 2*W := by simp
      _ < ∑ x ∈ T, N*w x := sum_lt_sum_of_nonempty hpos fun x hx =>
        Nat.lt_of_not_ge (mem_filter.mp hx).2
      _ ≤ ∑ x, N*w x := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = N*W := by rw [← mul_sum]
    nlinarith
  have hh : 2^(m-1) ≤ S.card+1 := by
    have hN : N = 2^(m-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact hv
    omega
  obtain ⟨A,ha,B,hb,hmA,hmB,ht⟩ := split g S (m-1) hh
  by_cases hA : m ≤ 4*A.card
  · exact ⟨true,A,hmA,hA,fun v h => (mem_filter.mp (ha h)).2⟩
  exact ⟨false,B,hmB,by omega,fun v h => (mem_filter.mp (hb h)).2⟩

end Ramsey.Core
