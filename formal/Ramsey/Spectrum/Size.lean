module
public import Ramsey.Spectrum.Square
public import Ramsey.Spectrum.Cap
public import Ramsey.Spectrum.Monomials

/-! # Every determining set has at least as many points as squarefree monomials -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Spectrum

variable {F : Type} [Field F] {n l : ℕ}

theorem min_card {A : Finset (Vert n)} (ha : Determines (rm F l) (A : Set (Vert n))) :
    dim n l ≤ A.card := by
  let B := ball n l
  let col' := fun s : B => fun x : A => bitMon F s.val x.val
  have li : LinearIndependent F col' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hd : ∑ s : B, g s • bitMon F s.val = 0 := by
      apply ha
      · exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_,(mem_filter.mp s.property).2,rfl⟩)
      intro x hx
      simpa only [col',Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using
        congrFun hg ⟨x,hx⟩
    have h : ∀ k, ∀ s : B, s.val.card = k → g s = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro s hs
        have h₀ := congrFun hd (pt s.val)
        rw [Finset.sum_apply,Finset.sum_eq_single s] at h₀
        · simpa [bit_at] using h₀
        · intro i _ hi
          rw [Pi.smul_apply,bit_at]
          by_cases hu : i.val ⊆ s.val
          · have hc : i.val.card < k := by
              rw [← hs]
              exact card_lt_card ⟨hu,fun hn => hi (Subtype.ext (Subset.antisymm hu hn))⟩
            rw [ih _ hc i rfl,zero_smul]
          · rw [ite_eq_right hu,smul_zero]
        · simp
    exact fun i => h _ i rfl
  simpa only [Module.finrank_pi,B,Fintype.card_coe,card_ball] using li.fintype_card_le_finrank

end Ramsey.Spectrum
