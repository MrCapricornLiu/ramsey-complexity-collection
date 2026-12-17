module
public import Ramsey.Redundant.Tests

/-! # Sharp upper bounds using just quadratic factors -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {n w : ℕ}

def query (p q i : Fin n) : Func (Var n) :=
  if i = p then P i + H n else if i = q then P i + D n else P i

theorem cover_queries {p q : Fin n} (hne : p ≠ q) (x : Point (Var n)) :
    ∃ i, query p q i x ≠ 0 := by
  cases hh : h x
  · have hd := not_ne_iff.mp (mt (D_iff x).mp (by simp [hh]))
    by_cases hz : Nil (data x)
    · refine ⟨p,?_⟩
      have hp := not_ne_iff.mp (mt (P_iff p x).mp (by simp [hz p]))
      simpa [query,hp] using (H_iff x).mpr (.inl hz)
    by_contra! he
    have active (i : Fin n) (hi : data x i = true) : i = p := by
      by_contra hn
      apply (P_iff i x).mpr ⟨hh,hi⟩
      have hh' := he i
      rw [query,ite_eq_right hn] at hh'
      split at hh' <;> simpa [hd] using hh'
    have hs : Single (data x) p := by
      intro i
      refine ⟨active i,?_⟩
      rintro rfl
      unfold Nil at hz
      push Not at hz
      obtain ⟨j,hj⟩ := hz
      have hj' : data x j = true := by simpa using hj
      rwa [← active j hj']
    have h₀ : H n x = 0 := by
      by_contra hn
      rcases (H_iff _).mp hn with h | ⟨_,h|⟨r,hr⟩⟩
      · exact hz h
      · simp [hh] at h
      exact hr.multiple p hs
    exact (P_iff p x).mpr ⟨hh,hs.at_self⟩ (by simpa [query,h₀] using he p)
  have hp (i) := not_ne_iff.mp (mt (P_iff i x).mp (by simp [hh]))
  cases hg : g x
  · refine ⟨q,?_⟩
    simpa [query,hne.symm,hp] using (D_iff x).mpr ⟨hg,hh⟩
  refine ⟨p,?_⟩
  simpa [query,hp] using (H_iff x).mpr (.inr ⟨hg,.inl hh⟩)

theorem of_two {σ : Type} [DecidableEq σ] (a b : σ × Bool) (hw : 2 ≤ w) :
    failure {a,b} ∈ V σ w := by
  apply small_inputs (C:=fun _ : Unit => {a,b}) _ _ ⟨(),rfl⟩
  intro _
  exact (card_insert_le _ _).trans (by simpa using hw)

theorem H_mem (n : ℕ) : H n ∈ span K (Core.inputs (base n)) := by
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact subset_span ⟨.inr (.inl true),rfl⟩
    exact Submodule.sum_mem _ fun i _ => subset_span ⟨.inl (.inr i),rfl⟩
  exact Submodule.sum_mem _ fun p _ => subset_span ⟨.inr (.inr p),rfl⟩

theorem purchase {I σ : Type} [Fintype I] [Fintype σ] {B : I → Row σ}
    (hw : 1 ≤ w) {Z : Finset (Func σ)} (hz : Tests Z (span K (Core.inputs B)))
    (hl : ∃ f ∈ Z, ∀ g ∈ Z, g ≠ f → g ∈ V σ w) :
    ∃ t ∈ Cost B w, t ≤ Fintype.card I + Z.card/2 := by
  have hp (f) (hf : f ∈ rows B) : Parity.IsProduct w f := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact failure_product _ hw
  obtain ⟨t,ht,h⟩ := buy (rows_eq B).subset hp (T:=Z) (by rwa [rows_eq]) hl
  have hc : (rows B).card ≤ Fintype.card I := card_image_le.trans card_univ.le
  exact ⟨t,ht,h.trans (Nat.add_le_add hc le_rfl)⟩

theorem base_upper {p q : Fin n} (hne : p ≠ q) (hw : 2 ≤ w) :
    ∃ t ∈ Cost (base n) w, t ≤ Fintype.card (Idx n) + n/2 := by
  let Z := univ.image (query p q)
  have hz : Tests Z (span K (Core.inputs (base n))) := by
    constructor
    · intro f hf
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      have hp : P i ∈ span K (Core.inputs (base n)) := subset_span ⟨.inl (.inl i),rfl⟩
      unfold query
      split
      · exact Submodule.add_mem _ hp (H_mem _)
      split
      · exact Submodule.add_mem _ hp (subset_span ⟨.inr (.inl false),rfl⟩)
      exact hp
    intro x
    obtain ⟨i,hi⟩ := cover_queries hne x
    exact ⟨_,mem_image_of_mem (query p q) (mem_univ i),hi⟩
  have hl : ∃ f ∈ Z, ∀ t ∈ Z, t ≠ f → t ∈ V (Var n) w := by
    refine ⟨_,mem_image_of_mem (query p q) (mem_univ p),?_⟩
    intro t ht hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have hi : i ≠ p := fun e => hn (by rw [e])
    have hp : P i ∈ V (Var n) w := of_two (σ:=Var n) (.inl true,true) (.inr i,false) hw
    rw [query,ite_eq_right hi]
    split
    · exact Submodule.add_mem _ hp (of_two (σ:=Var n) (.inl false,true) (.inl true,false) hw)
    exact hp
  obtain ⟨t,ht,h⟩ := purchase (by omega) hz hl
  have hc : Z.card ≤ n := card_image_le.trans (by simp)
  exact ⟨t,ht,h.trans (by omega)⟩

end Ramsey.Redundant
