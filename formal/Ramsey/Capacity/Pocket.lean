module
public import Ramsey.Capacity.Board

/-! # Linear separation of heavy prefixes over any field -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m d n : ℕ} {F ι : Type} [Field F]

theorem Local.sum (T : Finset ι) (f : ι → Vert m → F) (h : ∀ i, Local (f i) n) :
    Local (fun x => ∑ i ∈ T, f i x) n := by
  induction T using Finset.induction_on with
  | empty => simpa using Local.const (m:=m) (0:F) n
  | insert i T hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem coordinates (F : Type) [Field F] (H : Finset (Vert d)) :
    ∃ S : Finset (Fin d), S.card ≤ H.card ∧
      ∃ c : Fin d → S → F, ∀ x ∈ H, ∀ r, bit F r x = ∑ i : S, c r i * bit F i.val x := by
  let v (r : Fin d) (x : H) := bit F r x.val
  obtain ⟨A,ha,hb⟩ := exists_maximal_linearIndepOn F v
  let S := A.toFinset
  have he : (S : Set (Fin d)) = A := Set.coe_toFinset A
  rw [← he] at ha hb
  have hi : LinearIndependent F (fun i : S => v i.val) := ha
  have hs : S.card ≤ H.card := by
    simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using
      hi.fintype_card_le_finrank
  have span (r : Fin d) : v r ∈ Submodule.span F (v '' (S : Set (Fin d))) := by
    by_cases h : r ∈ (S : Set (Fin d))
    · exact Submodule.subset_span ⟨r,h,rfl⟩
    obtain ⟨a,ha',hv⟩ := hb r h
    exact (Submodule.smul_mem_iff _ ha').mp hv
  have coeff (r : Fin d) : ∃ c : S → F, ∑ i : S, c i • v i.val = v r := by
    apply (Submodule.mem_span_range_iff_exists_fun F (v:=fun i : S => v i.val)).mp
    have e : Set.range (fun i : S => v i.val) = v '' (S : Set (Fin d)) := by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,i.property,rfl⟩
      rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,h⟩,rfl⟩
    rw [e]
    exact span r
  choose c hc using coeff
  refine ⟨S,hs,c,?_⟩
  intro x hx r
  have hr := congrFun (hc r) (⟨x,hx⟩ : H)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v] using hr.symm

/-- An arbitrary set H sits inside a pocket of size at most 2^#H.
The complement is covered by supports of linear forms vanishing on
the entire pocket. -/
theorem pocket (F : Type) [Field F] (ix : Fin d → Fin m) (H : Finset (Vert d)) :
    ∃ P : Finset (Vert d), H ⊆ P ∧ P.card ≤ 2^H.card ∧
      ∀ x : Vert m, headBits ix x ∉ P →
        ∃ f : Vert m → F, Local f 1 ∧ f x ≠ 0 ∧ ∀ y, f y ≠ 0 → headBits ix y ∉ P := by
  obtain ⟨S,hs,c,hc⟩ := coordinates F H
  let P := univ.filter fun x : Vert d => ∀ r, bit F r x = ∑ i : S, c r i * bit F i.val x
  have hp (x : Vert d) :
      x ∈ P ↔ ∀ r, bit F r x = ∑ i : S, c r i * bit F i.val x :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let g (x : Vert d) (i : S) := x i.val
  have hg : Set.InjOn g (P : Set (Vert d)) := by
    intro x hx y hy h
    funext r
    have he : bit F r x = bit F r y := by
      rw [(hp x).mp hx r,(hp y).mp hy r]
      apply sum_congr rfl
      intro i _
      have e : x i.val = y i.val := congrFun h i
      simp [bit,e]
    cases hx' : x r <;> cases hy' : y r <;> simp_all only [bit,Bool.false_eq_true,
      ↓reduceIte,zero_ne_one,one_ne_zero]
  refine ⟨P,fun x hx => (hp x).mpr (hc x hx),?_,?_⟩
  · calc
      _ = (P.image g).card := (card_image_of_injOn hg).symm
      _ ≤ Fintype.card (S → Bool) := card_le_univ _
      _ = 2^S.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hs
  intro x h
  rw [hp] at h
  push Not at h
  obtain ⟨r,hr⟩ := h
  have he (i : S) : Local (fun z : Vert m => c r i * bit F (ix i.val) z) 1 :=
    (Local.const _ 0).mul (local_bit F _)
  have hl := (local_bit F (ix r)).sub (Local.sum univ _ he)
  refine ⟨_,hl,sub_ne_zero.mpr hr,?_⟩
  intro y hy hpy
  exact hy (sub_eq_zero.mpr ((hp _).mp hpy r))

end Ramsey.Capacity
