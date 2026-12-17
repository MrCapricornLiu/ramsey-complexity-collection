module
public import Ramsey.Slice.Challenge

/-! # A sample whose large sublists cannot lift into small subspaces

The head coordinates of a lift are unrestricted and may be chosen after
the sample is known. Count ordered generators and coefficient matrices.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Module Submodule
namespace Ramsey.Slice
open Parity (K)

variable {V Z I : Type} [Fintype V] [Nonempty V] [Fintype Z] [Fintype I]

theorem restrict [DecidableEq I] (e : I ↪ Z) (f : (I → V) → ℝ) :
    (𝔼 y : Z → V, f (y ∘ e)) = 𝔼 b, f b := by
  let A := Set.range e
  let relabel : (A → V) ≃ (I → V) :=
    Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl V)
  let split : (Z → V) ≃ (I → V) × (↥(Aᶜ) → V) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => V)).trans
      (Equiv.prodCongr relabel (Equiv.refl _))
  trans 𝔼 p : (I → V) × (↥(Aᶜ) → V), f p.1
  · exact Fintype.expect_equiv split _ _ fun _ => rfl
  rw [← univ_product_univ,expect_product]
  simp

theorem avoid_lists [DecidableEq I] {W : Type} [Fintype W] (bad : W → I → V)
    (h : Fintype.card Z ^ Fintype.card I * Fintype.card W < Fintype.card (I → V)) :
    ∃ y : Z → V, ∀ (e : I ↪ Z) (w : W), y ∘ e ≠ bad w := by
  let R := (I ↪ Z) × W
  let P (i : R) (y : Z → V) := y ∘ i.1 = bad i.2
  have hc : Fintype.card R < Fintype.card (I → V) := by
    unfold R
    rw [Fintype.card_prod]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) h
    rw [← Fintype.card_fun]
    exact Fintype.card_le_of_injective (fun e => (e : I → Z)) Embedding.coe_injective
  have hp (i : R) : (𝔼 y, flag (P i y)) ≤ 1/(Fintype.card (I → V):ℝ) := by
    refine le_of_eq ((restrict i.1 (fun b => flag (b = bad i.2))).trans ?_)
    rw [Fintype.expect_eq_sum_div_card]
    rw [Fintype.sum_eq_single (bad i.2) (fun v hv => by simp [flag,hv])]
    simp [flag]
  by_contra! hn
  have hbad (y : Z → V) : ∃ i, P i y := by
    obtain ⟨e,w,he⟩ := hn y
    exact ⟨(e,w),he⟩
  have hle := flag_union_bound (fun _ => True) P (fun y _ => hbad y) hp
  simp only [flag,ite_true,Fintype.expect_const,mul_one_div] at hle
  have hc' : (Fintype.card R : ℝ) < Fintype.card (I → V) := by exact_mod_cast hc
  exact (div_lt_one (by positivity : 0 < (Fintype.card (I → V):ℝ))).mpr hc' |>.not_ge hle

variable {F : Type} [AddCommGroup F] [Module K F] [FiniteDimensional K F] {n : ℕ}

omit [Fintype I] in
theorem pad_span (z : I → F) (h : finrank K (span K (Set.range z)) ≤ n) :
    ∃ b : Fin n → F, ∃ c : I → Fin n → K, ∀ i, z i = ∑ j, c i j • b j := by
  obtain ⟨T,_,hc,he,_⟩ := exists_finset_span_eq_linearIndepOn K (Set.range z)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥T) (β:=Fin n) (by simpa [hc] using h)
  let b := Function.extend e (fun i => i.val) 0
  have hT : (↑T : Set F) ⊆ Set.range b := by
    intro v hv
    exact ⟨e ⟨v,hv⟩,e.injective.extend_apply _ _ _⟩
  have hmem (i) : z i ∈ span K (Set.range b) := by
    apply span_mono hT
    rw [he]
    exact subset_span ⟨i,rfl⟩
  choose c h using fun i => (mem_span_range_iff_exists_fun K).mp (hmem i)
  exact ⟨b,c,fun i => (h i).symm⟩

theorem lift_rank [Fintype F] (f : F → V)
    (h : Fintype.card Z ^ Fintype.card I * (Fintype.card F ^ n * (2^n)^Fintype.card I) <
      Fintype.card V ^ Fintype.card I) :
    ∃ y : Z → V, ∀ (e : I ↪ Z) (z : I → F), f ∘ z = y ∘ e →
      n < finrank K (span K (Set.range z)) := by
  let W := (Fin n → F) × (I → Fin n → K)
  let bad (w : W) (i : I) := f (∑ j, w.2 i j • w.1 j)
  obtain ⟨y,hy⟩ := avoid_lists (Z:=Z) bad (by simpa [W,K,ZMod.card] using h)
  refine ⟨y,fun e z hz => ?_⟩
  by_contra! hs
  obtain ⟨b,c,hc⟩ := pad_span z hs
  apply hy e (b,c)
  rw [← hz]
  exact funext fun i => congrArg f (hc i)

end Ramsey.Slice
