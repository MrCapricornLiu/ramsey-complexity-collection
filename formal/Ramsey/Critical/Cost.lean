module
public import Ramsey.Critical.Half

/-! # Comparison with the minimum unsatisfiable subformula size -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}
open StrictResPC (indicator literal literal_degree indicator_one)
open MvPolynomial (totalDegree_finsetProd)
open Ramsey.Core (coreSizes)

variable {ι : Type} {C : ι → Finset (σ × Bool)} {u : ℕ}
    {B T : Finset (Func σ)}

def failure (c : Finset (σ × Bool)) : Func σ := booleanEval (indicator K c)

theorem failure_iff (c : Finset (σ × Bool)) (x : Point σ) :
    failure c x ≠ 0 ↔ ∀ l ∈ c, x l.1 ≠ l.2 :=
  ((show ∀ b : K, b ≠ 0 ↔ b = 1 by decide) _).trans (indicator_one K _ _)

theorem failure_product (c : Finset (σ × Bool)) (hw : 1 ≤ w) :
    Parity.IsProduct w (failure c) := by
  refine ⟨_,c,fun l => booleanEval (literal K l),
    fun l _ => booleanEval_mem_rm _ ((literal_degree K l).trans hw),?_⟩
  funext x
  rw [failure,indicator,booleanEval,map_prod,prod_apply]
  rfl

theorem small_inputs (hd : ∀ i, (C i).card ≤ w) : ∀ f ∈ Core.inputs C, f ∈ V σ w := by
  rintro _ ⟨i,rfl⟩
  apply booleanEval_mem_rm
  unfold indicator
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ C i, 1 := sum_le_sum fun l _ => literal_degree K l
    _ ≤ w := by simpa using hd i

theorem core_basis (h : u ∈ coreSizes C) :
    ∃ B : Finset (Func σ), (↑B : Set (Func σ)) ⊆ Core.inputs C ∧ B.card ≤ u ∧
      ∀ x, ∃ f ∈ span K (↑B : Set (Func σ)), f x ≠ 0 := by
  obtain ⟨U,rfl,h⟩ := h
  push Not at h
  let B := U.image (failure ∘ C)
  refine ⟨B,?_,card_image_le,?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨i,rfl⟩
  intro x
  obtain ⟨i,hi,hx⟩ := h x
  exact ⟨_,subset_span (mem_image_of_mem (failure ∘ C) hi),(failure_iff _ _).mpr hx⟩

theorem rank_lower [Fintype σ] (hu : IsLeast (coreSizes C) u)
    (hb : (↑B : Set (Func σ)) ⊆ Core.inputs C)
    (ht : Tests T (span K (↑B : Set (Func σ)))) :
    u ≤ finrank K (span K (↑B : Set (Func σ))) := by
  obtain ⟨D,hd,hc,he,_⟩ := exists_finset_span_eq_linearIndepOn K (↑B : Set (Func σ))
  have h (f : D) : ∃ i, failure (C i) = f.val := hb (hd f.property)
  choose i hi using h
  have hv : (D.attach.image i).card ∈ coreSizes C := by
    refine ⟨D.attach.image i,rfl,?_⟩
    push Not
    intro x
    obtain ⟨f,hf,hx⟩ := covered (B:=D) (T:=T) (by rwa [he]) x
    let p : D := ⟨f,hf⟩
    refine ⟨i p,mem_image_of_mem _ (mem_attach _ _),(failure_iff _ _).mp ?_⟩
    rw [hi]
    exact hx
  exact (hu.2 hv).trans (card_image_le.trans (card_attach.trans hc).le)

theorem short : Upper := by
  intro σ ι _ C u w hu hd
  obtain ⟨B,hB,hc,h⟩ := core_basis hu.1
  obtain ⟨T,hT,ht⟩ := whole h
  obtain ⟨t,hh,he⟩ := upper (small_inputs hd) (show _ ∈ Prices (Core.inputs C) from ⟨B,T,hB,hT,rfl⟩)
  exact ⟨t,hh,he.trans (Nat.add_le_add ((finrank_span_finset_le_card (R:=K) B).trans hc) ht)⟩

end Ramsey.Critical
