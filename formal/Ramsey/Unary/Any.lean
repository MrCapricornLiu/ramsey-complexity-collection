module
public import Ramsey.Unary.Induced

/-! # Unbounded ambient vertex sets -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

open Function Restriction

variable {V : Type} [Fintype V] [LinearOrder V]

lemma limit_probability {E H : (V → V → Prop) → Prop} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ∀ R, E R → H R) :
    probability p E ≤ probability p H := by
  apply sum_le_sum
  intro g _
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => ?_)
  · unfold flag
    split
    · rename_i hx
      exact le_of_eq (ite_eq_left (h _ hx)).symm
    split <;> norm_num
  split
  · exact hp
  · exact sub_nonneg.mpr hp'

omit [LinearOrder V] in
lemma card_sub (A : V → Prop) (U : Finset V) (hu : ∀ v, A v → v ∈ U) :
    (univ.filter (fun v : U => A v.val)).card = (univ.filter A).card := by
  apply card_bij (fun v _ => v.val)
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro j hj
  have hh := (mem_filter.mp hj).2
  exact ⟨⟨j,hu j hh⟩,mem_filter.mpr ⟨mem_univ _,hh⟩, rfl⟩

theorem any_size : AnyGoal := by
  intro α b c d hα hb hc hd he
  filter_upwards [blocks α b c d hα hb hc hd he, make_room hα hb hd hc
    (le_refl 0) (by linarith)] with a hb' ha
  intro k hk hkn V _ _ _ A hA
  have hak : k ≤ a := by
    have := ha.2.1
    exact_mod_cast (show (k:ℝ) ≤ a by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hk' : 0 < k := by
    by_contra! hz
    have := hk.1
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at this
    linarith
  let U := univ.biUnion (fun i => univ.filter (A i))
  have hu (i v) (h : A i v) : v ∈ U :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hw : Fintype.card U ≤ a^2 := by
    rw [Fintype.card_coe]
    refine (card_biUnion_le_card_mul univ _ a (fun i _ => (hA i).le)).trans ?_
    rw [card_univ,Fintype.card_fin,sq]
    exact Nat.mul_le_mul_right _ hak
  let f : U → V := Subtype.val
  have hr (i) : (univ.filter (rows f A i)).card = a :=
    (card_sub (A i) U (hu i)).trans (hA i)
  have hl : a ≤ Fintype.card U := (hr ⟨0,hk'⟩).ge.trans (card_le_univ _)
  have h := hb' k hk hkn U hl hw _ hr
  rw [← induced f (show StrictMono f from fun _ _ hx => hx)] at h
  have hx := ha.2.2 k a hk hkn (by rw [rpow_zero]; linarith [ha.1])
  refine (limit_probability hx.p_pos.le hx.p_le ?_).trans h
  intro R hR hH
  exact hR (preserves (f:=f) Subtype.val_injective
    (fun i v hv => ⟨⟨v,hu i v hv⟩,rfl⟩) hH)

end Ramsey.Unary
