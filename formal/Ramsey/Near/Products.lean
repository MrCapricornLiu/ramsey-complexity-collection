module
public import Ramsey.Near.Inputs

/-! # Strict products from low-degree tests in the input span -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset Submodule
namespace Ramsey.Near
open Parity (K V Func)
open Local Search

variable {m d : ℕ} {g : RG m} {U A : Finset (Idx m)}

theorem products (hd : 1 ≤ d) (hu : Covers g U) (hr : Repairs g d U A) :
    ∃ t ∈ Critical.Counts (Core.inputs (Core.signed g)) d,
      t ≤ A.card + (3*m*m+1)/2 := by
  let B := A.image (atom g)
  let I := span K (↑B : Set (Func (Variable m)))
  have hc (x) : ∃ f ∈ I ⊓ V (Variable m) d, f x ≠ 0 := by
    obtain ⟨t,ht,he⟩ := hu x
    obtain ⟨b,hb,ha,hv⟩ := hr t ht
    exact ⟨test g t.1 b,⟨in_span ha,hv⟩,(test_iff _ _ _ _).mpr
      ⟨by rw [he.1,hb]; exact one_ne_zero,by rw [he.1]; exact he.2⟩⟩
  obtain ⟨T,hT,ht⟩ := Critical.whole hc
  have hB : (↑B : Set (Func (Variable m))) ⊆ Core.inputs (Core.signed g) := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨pack m i,rfl⟩
  have hp (f) (hf : f ∈ B) : Parity.IsProduct d f := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact Critical.failure_product _ hd
  have hi : Critical.Tests T I := ⟨fun f hf => (hT.1 f hf).1,hT.2⟩
  obtain ⟨f,hf,_⟩ := hT.2 (fun _ => false)
  obtain ⟨k,hk,he⟩ := Critical.buy hB hp hi ⟨f,hf,fun _ he _ => (hT.1 _ he).2⟩
  have h : Fintype.card (Variable m) = 3*m*m+1 := by simp [Variable,Position]
  rw [h] at ht
  exact ⟨k,hk,he.trans (Nat.add_le_add card_image_le ht)⟩

end Ramsey.Near
