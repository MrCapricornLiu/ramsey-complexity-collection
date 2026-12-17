module
public import Ramsey.Spectrum.Digits

/-! # Stacking the systems without changing any row -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Spectrum

variable {D : Finset ℕ} {d h : ℕ} {F : Type} [Field F]

theorem different_kinds {R : Finset (Wire h)} (hr : Row d R) :
    Set.InjOn (kind (h:=h)) (R : Set (Wire h)) := by
  rcases hr with rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simp [Set.InjOn]
  · simp [Set.InjOn]
  · simp [Set.InjOn,kind,a,u]
  · simp [Set.InjOn,kind,b,u]
  by_cases he : digit d i <;> simp [Set.InjOn,step,he,kind,u,a,b]

/-- The same variable names can be reused for different integers. -/
abbrev Index (D : Finset ℕ) (h : ℕ) := ↥D × Wire h

def tag (d : D) (R : Finset (Wire h)) : Finset (Index D h) :=
  R.image (fun j => (d,j))

def Allowed (D : Finset ℕ) (h : ℕ) (T : Finset (Index D h)) : Prop :=
  ∃ (d : D) (R : Finset (Wire h)), Row d.val R ∧ T = tag d R

def TrivialKernel {I : Type} (E : Finset I → Prop) (F : Type) [Field F] : Prop :=
  ∀ f : I → F, (∀ T, E T → ∑ i ∈ T, f i = 0) → f = 0

theorem sum_tag (f : Index D h → F) (p : D) (R : Finset (Wire h)) :
    ∑ i ∈ tag p R, f i = ∑ j ∈ R, f (p,j) :=
  sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)

theorem arithmetic (hd : ∀ d ∈ D, 0 < d ∧ d < 2^h) :
    TrivialKernel (Allowed D h) F ↔ ∀ d ∈ D, (d:F) ≠ 0 := by
  constructor
  · intro ht d hD he
    let p : D := ⟨d,hD⟩
    let f : Index D h → F := fun a => if a.1 = p then witness F d a.2 else 0
    have hzero : f = 0 := by
      apply ht
      rintro T ⟨q,R,hr,rfl⟩
      rw [sum_tag]
      by_cases eq : q = p
      · subst q
        simpa [f] using witness_kernel (hd d hD).2 he R hr
      simp [f,eq]
    have eq := congrFun hzero (p,none)
    simp [f,witness] at eq
  intro hn f hf
  have hloc (p : D) : Kernel p.val (fun j : Wire h => f (p,j)) := by
    intro R hr
    exact (sum_tag f p R).symm.trans (hf _ ⟨p,R,hr,rfl⟩)
  funext x
  exact congrFun (no_kernel (hd x.1 x.1.property).2 (hn _ x.1.property) _ (hloc x.1)) x.2

end Ramsey.Spectrum
