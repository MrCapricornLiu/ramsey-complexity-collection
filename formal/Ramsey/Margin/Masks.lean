module
public import Ramsey.Implant.Patterns

/-! # Common neighbours that survive every compulsory deletion -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
variable {ι : Type} {J : Finset ι}


def holes (q : Pattern J) : Finset ↥J := univ.filter fun j => q j ≠ true

def accepts (q y : Pattern J) : Prop :=
  (∀ j, q j = true → y j = true) ∧ (y = (fun _ => true) → q = (fun _ => true))

theorem self (q : Pattern J) : accepts q q := ⟨fun _ => id,id⟩

theorem other (hj : J.Nonempty) (q : Pattern J) : ∃ y, ¬ accepts q y := by
  by_cases h : q = fun _ => true
  · obtain ⟨j,hj⟩ := hj
    exact ⟨fun _ => false,fun ht => Bool.false_ne_true (ht.1 ⟨j,hj⟩ (by rw [h]))⟩
  exact ⟨fun _ => true,fun ht => h (ht.2 rfl)⟩

theorem holes_le (q : Pattern J) : (holes q).card ≤ J.card := by
  simpa using (card_le_univ (holes q))

theorem holes_code [DecidableEq ι] {V : Finset ι} (hv : V ⊆ J) :
    (holes (code J V)).card = J.card - V.card := by
  have he : (holes (code J V)).image Subtype.val = J \ V := by
    ext j
    simp [holes,code,and_comm]
  rw [← card_sdiff_of_subset hv,← he,card_image_of_injective _ Subtype.val_injective]

theorem mass [DecidableEq ι] (q : Pattern J) :
    2^(holes q).card ≤ 2*(univ.filter (accepts q)).card := by
  let C := univ.filter (accepts q)
  let f := fun (u : ↥(holes q) → Bool) (j : ↥J) =>
    if hj : j ∈ holes q then u ⟨j,hj⟩ else true
  have hf : Injective f := by
    intro u v he
    funext j
    simpa [f,j.property] using congrFun he j.val
  have hc : 1 ≤ C.card := card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,self q⟩⟩
  have hs : univ.image f ⊆ insert (fun _ => true) C := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    rw [mem_insert]
    apply or_iff_not_imp_left.mpr
    intro hn
    exact mem_filter.mpr ⟨mem_univ _,fun j hj => by simp [f,holes,hj],
      fun he => False.elim (hn he)⟩
  have ht := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_bool] at ht
  exact ht.trans (by rw [two_mul]; exact Nat.add_le_add_left hc _)

theorem active_rate [DecidableEq ι] (q : Pattern J) :
    (2:ℝ)^((holes q).card+1) / 2^(J.card+2) ≤ rate (accepts q) := by
  rw [rate,Fintype.expect_eq_sum_div_card]
  simp only [flag,sum_boole,Pattern,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Nat.cast_pow,Nat.cast_ofNat]
  have hm : (2:ℝ)^(holes q).card ≤ 2*(↑(univ.filter (accepts q)).card:ℝ) := by
    exact_mod_cast mass q
  rw [pow_succ,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ 2^J.card by positivity)]

end Ramsey.Margin
