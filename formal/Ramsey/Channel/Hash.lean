module
public import Ramsey.Channel.Distance
public import Ramsey.Local.Color

/-! # Uniform binary hashing, including pairwise independence -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

variable {I : Type} {q : ℕ}

abbrev Tags (q : ℕ) := Fin q → K
abbrev Check (I : Type) (q : ℕ) := (I → K) →ₗ[K] Tags q

@[instance_reducible] def finiteChecks (I : Type) [Fintype I] (q : ℕ) : Fintype (Check I q) :=
  Fintype.ofInjective (fun a => (a : (I → K) → Tags q))
    (fun _ _ h => LinearMap.ext (congrFun h))

private theorem kernel_mass {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (L : A →+ B) (hl : Surjective L) :
    (𝔼 x, flag (L x = 0)) = (Fintype.card B : ℝ)⁻¹ := by
  have hs (b : B) : (𝔼 x, flag (L x = b)) = (𝔼 x, flag (L x = 0)) := by
    obtain ⟨a,rfl⟩ := hl b
    symm
    apply Fintype.expect_equiv (Equiv.addRight a)
    intro x
    simp [map_add]
  calc
    _ = 𝔼 b : B, 𝔼 x, flag (L x = b) := by simp_rw [hs]; exact (Fintype.expect_const _).symm
    _ = 𝔼 x, 𝔼 b : B, flag (L x = b) := expect_comm _ _ _
    _ = _ := by
      rw [← Fintype.expect_const (ι:=A) (Fintype.card B : ℝ)⁻¹]
      apply Finset.expect_congr rfl
      intro x _
      simp [flag]

def tag (z : I → K) : Check I q →+ Tags q where
  toFun a := a z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem hit (z : I → K) (hz : z ≠ 0) :
    ∃ i, z i = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact ⟨i,(show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hi⟩

theorem one_tag (z : I → K) (hz : z ≠ 0) : Surjective (tag (q:=q) z) := by
  obtain ⟨i,hi⟩ := hit z hz
  intro a
  refine ⟨(LinearMap.proj i).smulRight a,?_⟩
  change z i • a = a
  rw [hi,one_smul]

theorem two_tags (z y : I → K) (hz : z ≠ 0) (hy : y ≠ 0) (hne : z ≠ y) :
    Surjective ((tag (q:=q) z).prod (tag (q:=q) y)) := by
  obtain ⟨i,hi⟩ := hit z hz
  have he : y - y i • z ≠ 0 := by
    rw [sub_ne_zero]
    rcases (show ∀ b : K, b = 0 ∨ b = 1 by decide) (y i) with hb|hb
    · simpa [hb] using hy
    simpa [hb] using hne.symm
  obtain ⟨j,hj⟩ := hit _ he
  let L := (LinearMap.proj (R:=K) (φ:=fun _ : I => K) j) - z j • LinearMap.proj i
  have h₁ : L z = 0 := by simp [L,hi]
  have h₂ : L y = 1 := by simpa [L,mul_comm] using hj
  rintro ⟨a,b⟩
  refine ⟨(LinearMap.proj i).smulRight a + L.smulRight (b - y i • a),?_⟩
  apply Prod.ext
  · change z i • a + L z • (b - y i • a) = a
    rw [hi,h₁,one_smul,zero_smul,add_zero]
  change y i • a + L y • (b - y i • a) = b
  rw [h₂,one_smul,add_sub_cancel]

variable [Fintype (Check I q)]

theorem one_mass (z : I → K) (hz : z ≠ 0) :
    (𝔼 a : Check I q, flag (a z = 0)) = ((2:ℝ)^q)⁻¹ := by
  simpa [tag,Tags,K,Fintype.card_fun,ZMod.card] using kernel_mass _ (one_tag (q:=q) z hz)

theorem two_mass (z y : I → K) (hz : z ≠ 0) (hy : y ≠ 0) (hne : z ≠ y) :
    (𝔼 a : Check I q, flag (a z = 0 ∧ a y = 0)) = ((2:ℝ)^q * 2^q)⁻¹ := by
  simpa [tag,Tags,K,Fintype.card_fun,ZMod.card,Prod.ext_iff] using
    kernel_mass _ (two_tags (q:=q) z y hz hy hne)

end Ramsey.Channel
