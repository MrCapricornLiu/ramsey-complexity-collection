module
public import Ramsey.LowFailure
public import Ramsey.Separate

@[expose] public section

/-! # Low-degree graphs with uniform small induced subgraphs

This exhibit concerns the limits of detection. It does not provide
short parity refutations. -/

noncomputable section
open Function
open scoped BigOperators Classical
open BinaryRamsey (bit)
namespace Ramsey.Parity

set_option synthInstance.maxSize 1024
variable {m k d : ℕ}

def bothLow (d : ℕ) (g : RG m) : Prop :=
  (∀ y, (fun x => bit (g x y)) ∈ V (Fin m) d) ∧ (∀ x, (fun y => bit (g x y)) ∈ V (Fin m) d)

abbrev LowSample (m d : ℕ) := {g : RG m // bothLow d g}

instance : Nonempty (LowSample m d) :=
  ⟨⟨fun _ _ => false,fun _ => Submodule.zero_mem _,fun _ => Submodule.zero_mem _⟩⟩

theorem bit_xor (x y : Bool) : bit (xor x y) = bit x + bit y := by
  revert x y
  decide

theorem sample_low (g : LowSample m d) : LowGraph d g.val := by
  intro y
  simp only [edge, bit_xor]
  exact Submodule.add_mem _ (g.property.1 y) (g.property.2 y)

def flipLow (w g : LowSample m d) : LowSample m d := by
  refine ⟨fun x y => xor (g.val x y) (w.val x y),?_,?_⟩
  · intro y
    simp only [bit_xor]
    exact Submodule.add_mem _ (g.property.1 y) (w.property.1 y)
  · intro x
    simp only [bit_xor]
    exact Submodule.add_mem _ (g.property.2 x) (w.property.2 x)

theorem flipLow_inv (w : LowSample m d) : Involutive (flipLow w) := by
  intro g
  apply Subtype.ext
  funext x y
  simp [flipLow]

/-- Every directed bit matrix on a small prescribed tuple can be extended. -/
theorem interpolate_matrix (x : Fin k → Vert m) (hx : Injective x)
    (hd : k ≤ 2^d) (w : BitsGraph (Fin k)) :
    ∃ g : LowSample m d, ∀ i j, g.val (x i) (x j) = w i j := by
  choose p hp hs using separate x hx hd
  let f := fun u v => ∑ i, ∑ j, bit (w i j) * p i u * p j v
  let g : RG m := fun u v => decide (f u v = 1)
  have hf : ∀ u v, bit (g u v) = f u v := by
    have he : ∀ a : K, bit (decide (a = 1)) = a := by decide
    exact fun u v => he _
  have hlow : bothLow d g := by
    unfold bothLow
    simp only [hf]
    constructor
    · intro v
      have he : (fun u => f u v) = ∑ i, ∑ j, (bit (w i j) * p j v) • p i := by
        funext u
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_right_comm]
      rw [he]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun _ _ =>
        Submodule.smul_mem _ _ (hp i)
    · intro u
      have he : (fun v => f u v) = ∑ i, ∑ j, (bit (w i j) * p i u) • p j := by
        funext v
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [he]
      exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (hp j)
  refine ⟨⟨g,hlow⟩,?_⟩
  intro i j
  apply (BinaryRamsey.bit_inj _ _).mp
  change bit (g (x i) (x j)) = _
  rw [hf]
  simp [f, hs, mul_ite]

/-- Uniformity on every fixed k-tuple, for an arbitrary real observable. -/
theorem uniform_low (x : Fin k → Vert m) (hx : Injective x) (hd : k ≤ 2^d)
    (f : BitsGraph (Fin k) → ℝ) :
    (𝔼 g : LowSample m d, f (fun i j => g.val (x i) (x j))) = 𝔼 w, f w := by
  let r := fun g : LowSample m d => fun i j => g.val (x i) (x j)
  choose t ht using interpolate_matrix x hx hd
  have hmask (w : BitsGraph (Fin k)) :
      (𝔼 g, f (r (flipLow (t w) g))) = 𝔼 g, f (r g) :=
    Fintype.expect_bijective _ (flipLow_inv _).bijective (fun g => f (r (flipLow (t w) g)))
      (fun g => f (r g)) (fun _ => rfl)
  have hpoint (g : LowSample m d) :
      (𝔼 w, f (r (flipLow (t w) g))) = 𝔼 w, f w := by
    let shift := fun w : BitsGraph (Fin k) => fun i j => xor (r g i j) (w i j)
    have hinv : Involutive shift := by
      intro w
      funext i j
      simp [shift]
    apply Fintype.expect_bijective shift hinv.bijective
    intro w
    apply congrArg f
    funext i j
    simp [shift, r, flipLow, ht]
  calc
    _ = 𝔼 w, 𝔼 g, f (r (flipLow (t w) g)) := by
      simp_rw [hmask]
      exact (Fintype.expect_const _).symm
    _ = 𝔼 g, 𝔼 w, f (r (flipLow (t w) g)) := Finset.expect_comm _ _ _
    _ = _ := by simp_rw [hpoint]; exact Fintype.expect_const _

end Ramsey.Parity
