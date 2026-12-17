module
public import Ramsey.Slice.Plant
public import Ramsey.Slice.Volume

/-! # A separated label set on a small part of the rows -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Slice

variable {B X : Type} [Fintype B] [DecidableEq B] [Fintype X] {l : ℕ}

def diff (x y : B → Bool) := univ.filter fun b => x b ≠ y b

abbrev MaskPair (B : Type) [Fintype B] (l : ℕ) := (B → Bool) × ↥(sets B l)

def pair (w : MaskPair B l) (i : Bool) (b : B) :=
  if i && decide (b ∈ w.2.val) then !(w.1 b) else w.1 b

omit [Fintype X] in
theorem pair_hit (c : X → B → Bool) {x y} (hxy : x ≠ y)
    (he : (diff (c x) (c y)).card ≤ l) :
    ∃ (e : Bool ↪ X) (w : MaskPair B l), c ∘ e = pair w := by
  let e : Bool ↪ X := ⟨fun b => if b then y else x,by
    rintro (_|_) (_|_) <;> simp [hxy,Ne.symm hxy]⟩
  let D := diff (c x) (c y)
  have hd : D ∈ sets B l := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),he⟩
  refine ⟨e,(c x,⟨D,hd⟩),?_⟩
  funext i b
  cases i
  · rfl
  change c y b = if true && decide (b ∈ D) then !(c x b) else c x b
  simp only [D,diff,mem_filter,mem_univ,true_and,Bool.true_and,decide_eq_true_eq]
  cases c x b <;> cases c y b <;> decide

theorem pair_card (h : (Fintype.card X)^2 * (sets B l).card < 2^Fintype.card B) :
    Fintype.card X ^ Fintype.card Bool * Fintype.card (MaskPair B l) <
      Fintype.card (Bool → B → Bool) := by
  simp only [MaskPair,Fintype.card_bool,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe]
  rw [mul_comm (2^Fintype.card B),← mul_assoc,pow_two (2^Fintype.card B)]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

theorem separated (h : (Fintype.card X)^2 * (sets B l).card < 2^Fintype.card B) :
    ∃ c : X → B → Bool, ∀ x y, x ≠ y → l < (diff (c x) (c y)).card := by
  obtain ⟨c,hc⟩ := avoid_lists (Z:=X) (I:=Bool) (V:=B → Bool)
    (W:=MaskPair B l) pair (pair_card h)
  refine ⟨c,fun x y hxy => ?_⟩
  by_contra! he
  obtain ⟨e,w,hw⟩ := pair_hit c hxy he
  exact hc e w hw

omit [DecidableEq B] in
theorem volume (hb : Fintype.card B = 8*l) : (sets B l).card ≤ 2^(7*l) := by
  have h := weight B l (by norm_num : 0 ≤ (1/2:ℚ)) (by norm_num)
  have he : ((sets B l).card : ℚ) ≤ 2^(7*l) := by
    rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity),hb,pow_mul] at h
    apply h.trans
    rw [← mul_pow,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  exact_mod_cast he

abbrev Active (a : ℕ) := Fin (32768*a)

theorem labels {a : ℕ} (ha : 1 ≤ a) :
    ∃ c : Label a → Active a → Bool,
      ∀ x y, x ≠ y → 4096*a < (diff (c x) (c y)).card := by
  refine separated ?_
  have h := volume (l:=4096*a) (B:=Active a) (by simp [Active,← Nat.mul_assoc])
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ h) ?_
  simp only [Label,Active,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end Ramsey.Slice
