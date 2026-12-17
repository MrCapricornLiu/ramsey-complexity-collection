module
public import Ramsey.Exposure.Powers

/-! # Placing arbitrary prescribed indices and resampling the remaining slots -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {I E Z : Type} {A J : Finset I} {σ : J ↪ Z}

/-- Insert the prescribed values according to an injection. Any order
is allowed, so this also covers all ordered placements. -/
def fill (σ : J ↪ Z) (x : I → E) (y : Z → E) : Z → E :=
  Function.extend σ (fun i => x i.val) y

theorem placed (σ : J ↪ Z) (x : I → E) (y : Z → E) (i : J) :
    fill σ x y (σ i) = x i.val :=
  σ.injective.extend_apply _ _ _

theorem open_slot (σ : J ↪ Z) (x : I → E) (y : Z → E) {z : Z}
    (h : ¬∃ i, σ i = z) : fill σ x y z = y z :=
  Function.extend_apply' _ _ _ h

theorem fill_congr {x x' : I → E} (h : ∀ i ∈ J, x i = x' i) (σ : J ↪ Z) (y : Z → E) :
    fill σ x y = fill σ x' y := by
  unfold fill
  rw [show (fun i : J => x i.val) = (fun i : J => x' i.val) from
    funext fun i => h i.val i.property]

theorem fill_map {F : Type} (g : E → F) (σ : J ↪ Z) (x : I → E) (y : Z → E) :
    fill σ (g ∘ x) (g ∘ y) = g ∘ fill σ x y := by
  funext z
  by_cases hz : ∃ i, σ i = z
  · obtain ⟨i,rfl⟩ := hz
    rw [placed,comp_apply,comp_apply,placed]
  rw [open_slot _ _ _ hz,comp_apply,comp_apply,open_slot _ _ _ hz]

def narrow [DecidableEq I] (A : Finset I) (σ : J ↪ Z) : ↥(J ∩ A) ↪ Z where
  toFun := fun i => σ ⟨i.val,(mem_inter.mp i.property).1⟩
  inj' := by
    intro i j he
    exact Subtype.ext (congrArg (fun a : J => a.val) (σ.injective he))

/-- Each slot gets its random label from a different source, either
a prescribed index being resampled or an unprescribed slot. -/
def source (σ : J ↪ Z) : Z ↪ I ⊕ Z where
  toFun := fill σ Sum.inl Sum.inr
  inj' := by
    intro a b h
    by_cases ha : ∃ i, σ i = a
    · obtain ⟨i,rfl⟩ := ha
      rw [placed] at h
      by_cases hb : ∃ j, σ j = b
      · obtain ⟨j,rfl⟩ := hb
        rw [placed] at h
        exact congrArg σ (Subtype.ext (Sum.inl.inj h))
      rw [open_slot _ _ _ hb] at h
      contradiction
    rw [open_slot _ _ _ ha] at h
    by_cases hb : ∃ j, σ j = b
    · obtain ⟨j,rfl⟩ := hb
      rw [placed] at h
      contradiction
    rw [open_slot _ _ _ hb] at h
    exact Sum.inr.inj h

theorem sample_fill [DecidableEq I] (A : Finset I) (σ : J ↪ Z) (x : I → E) (p : I ⊕ Z → E) :
    fill σ (pin A x (p ∘ Sum.inl)) (p ∘ Sum.inr) =
      fill (narrow A σ) x (p ∘ source σ) := by
  funext z
  by_cases hz : ∃ i, σ i = z
  · obtain ⟨i,rfl⟩ := hz
    rw [placed]
    by_cases hi : i.val ∈ A
    · let b : ↥(J ∩ A) := ⟨i.val,mem_inter.mpr ⟨i.property,hi⟩⟩
      rw [pinned hi]
      exact (placed (narrow A σ) x (p ∘ source σ) b).symm
    have h : ¬ ∃ j, narrow A σ j = σ i := by
      rintro ⟨j,hj⟩
      have he : j.val = i.val := congrArg Subtype.val (σ.injective hj)
      exact hi (he ▸ (mem_inter.mp j.property).2)
    rw [fresh hi,open_slot _ _ _ h]
    change p (Sum.inl i.val) = p (fill σ Sum.inl Sum.inr (σ i))
    rw [placed]
  have h : ¬ ∃ j, narrow A σ j = z := by
    rintro ⟨j,hj⟩
    exact hz ⟨_,hj⟩
  rw [open_slot _ _ _ hz,open_slot _ _ _ h]
  change p (Sum.inr z) = p (fill σ Sum.inl Sum.inr z)
  rw [open_slot _ _ _ hz]

theorem slot_avg [DecidableEq I] [DecidableEq Z] [Fintype I] [Fintype Z] [Fintype E] [Nonempty E]
    (A : Finset I) (σ : J ↪ Z) (x : I → E) (f : (Z → E) → ℝ) :
    condAvg A x (fun w => 𝔼 y : Z → E, f (fill σ w y)) =
      𝔼 y : Z → E, f (fill (narrow A σ) x y) := by
  let G (q : (I → E) × (Z → E)) := f (fill σ (pin A x q.1) q.2)
  have h := Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow I Z E)
    (fun p : I ⊕ Z → E => f (fill (narrow A σ) x (p ∘ source σ))) G
    (fun p => congrArg f (sample_fill A σ x p).symm)
  rw [← univ_product_univ,expect_product] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · unfold condAvg
    exact expect_congr (by ext; simp) (fun _ _ => rfl)
  convert avg_restrict (source σ) (fun y => f (fill (narrow A σ) x y)) using 2
  ext
  simp

theorem avg_eq [DecidableEq I] [Fintype I] [Fintype E]
    (A : Finset I) (x : I → E) (f : (I → E) → ℝ) :
    condAvg A x f = 𝔼 z, f (pin A x z) := by
  unfold condAvg
  exact expect_congr (by ext; simp) (fun _ _ => rfl)

end Ramsey.Exposure
