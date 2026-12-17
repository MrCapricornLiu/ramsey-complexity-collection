module
public import Ramsey.Critical.Cost
public import Ramsey.Palette.Exact

/-! # A lower bound for tests supported on collisions

A product of r tests involving two rows each expands on at most 2r
rows. For the constant code the corresponding ideals multiply, so a
short cover would put the constant one into a proper board ideal.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}
open Palette (board plain supported supported_of_box Rich)

namespace Board
variable {ι X : Type} [DecidableEq ι] [Fintype ι] {r s : ℕ}
  {G : Family ι X} {f g : Arr ι X K}

abbrev Level (G : Family ι X) (r : ℕ) := idealSpace (plain X K) G r

def by_factor (g : Arr ι X K) : Arr ι X K →ₗ[K] Arr ι X K where
  toFun f := f*g
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _

theorem product (hf : f ∈ Level G r) (hg : g ∈ Level G s) :
    f*g ∈ Level G (r+s) := by
  have aux : Level G r ≤ (Level G (r+s)).comap (by_factor g) := by
    refine iSup₂_le fun S hs a ha => ?_
    have other : Level G s ≤ (Level G (r+s)).comap (by_factor a) := by
      refine iSup₂_le fun T ht b hb => ?_
      apply part_le_ideal _ _ ((card_union_le S T).trans (Nat.add_le_add hs ht))
      change b*a ∈ _ ⊓ _
      refine ⟨fun x hx => ?_,supported.box ?_⟩
      · rw [Pi.mul_apply,ha.1 x (G.shrink subset_union_left hx),mul_zero]
      intro x y he
      exact congrArg₂ (· * ·)
        (supported_of_box hb.2 x y (fun i hi => he i (mem_union_right _ hi)))
        (supported_of_box ha.2 x y (fun i hi => he i (mem_union_left _ hi)))
    change a*g ∈ Level G (r+s)
    rw [mul_comm]
    exact other hg
  exact aux hf

theorem complement (U : Finset (Func σ)) (a : (ι → X) → Point σ)
    (h : ∀ f ∈ U, f ∘ a ∈ Level G r) :
    1 - (∏ f ∈ U, (1 - f ∘ a)) ∈ Level G (r * U.card) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert f U hf ih =>
    let p := ∏ g ∈ U, (1 - g ∘ a)
    have hl : 1-p ∈ Level G (r * U.card) := ih (fun g hg => h g (mem_insert_of_mem hg))
    have he := h f (mem_insert_self f U)
    rw [card_insert_of_notMem hf, Nat.mul_succ,prod_insert hf]
    change 1-(1-f ∘ a)*p ∈ _
    rw [show 1-(1-f ∘ a)*p = (1-p) + f ∘ a - (1-p)*(f ∘ a) by ring]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (ideal_mono _ _ (Nat.le_add_right _ _) hl)
      (ideal_mono _ _ (Nat.le_add_left _ _) he)) (product hl he)

variable [Fintype X] [Nonempty X] {R : Finset X}

theorem proper (h : 2*r ≤ R.card + 1) :
    (1 : Arr ι X K) ∉ Level (board id R) r := by
  induction r with
  | zero =>
    rw [Level,ideal_zero,Submodule.mem_bot]
    exact one_ne_zero
  | succ r ih =>
    have hh : Rich id (plain X K) := fun c f hf hz =>
      funext fun x => (hf x c).trans (hz c rfl)
    intro he
    apply ih (by omega)
    refine descend (fun S hs => hh.regular (by omega)) ⟨he,?_⟩
    exact box_le_width _ (show (∅ : Finset ι).card ≤ r by simp)
      (mem_box.mpr fun _ _ _ => Palette.plain_one _ _)

theorem tests {I : Space σ} {T : Finset (Func σ)}
    (a : (ι → X) → Point σ) (ht : Tests T I)
    (h : ∀ f ∈ I, f ∘ a ∈ Level (board id R) r) :
    R.card + 1 < 2 * (r * T.card) := by
  by_contra! he
  have hz : (∏ f ∈ T, (1 - f ∘ a)) = (0 : Arr ι X K) := by
    funext x
    obtain ⟨p,hp,hx⟩ := ht.2 (a x)
    have h1 : p (a x) = 1 := (show ∀ b : K, b ≠ 0 → b = 1 by decide) _ hx
    rw [prod_apply]
    exact prod_eq_zero hp (by simp [h1])
  have hh := complement T a (fun _ hf => h _ (ht.1 _ hf))
  rw [hz,sub_zero] at hh
  exact proper he hh

end Board
end Ramsey.Critical
