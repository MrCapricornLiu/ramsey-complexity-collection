module
public import Ramsey.AdaptiveCode.PcrGoal

/-! # Charged PCR as a dictionary of approximately constant row factors -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {ι V : Type} {c : PcrExp ι V} {i : ι} {v x : V}

theorem mem_negSites : v ∈ negSites c i ↔ (v,false) ∈ (c.curry i).support := by
  constructor
  · intro h
    obtain ⟨⟨w,b⟩,hm,rfl⟩ := mem_image.mp h
    have hb : b = false := (mem_filter.mp hm).2
    subst b
    exact (mem_filter.mp hm).1
  · exact fun h => mem_image.mpr ⟨(v,false),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

/-- Any positive literal forces vanishing away from its point, even
when further positive or negative literals cause a contradiction. -/
theorem pcr_pos_zero (F : Type) [Field F]
    (hv : (v,true) ∈ (c.curry i).support) (hx : x ≠ v) :
    rowFactors (pcrFeatures ι V F) c i x = 0 := by
  unfold rowFactors rowMonomial Finsupp.prod
  refine Finset.prod_eq_zero hv ?_
  change pcrFeatures ι V F i (v,true) x ^ (c.curry i) (v,true) = 0
  have hz : pcrFeatures ι V F i (v,true) x = 0 := by simp [pcrFeatures,hx]
  rw [hz, zero_pow (Finsupp.mem_support_iff.mp hv)]

/-- In a row without positive literals, repeated negative literals
exclude only their distinct sites. This also handles an empty row. -/
theorem pcr_neg_one (F : Type) [Field F]
    (hp : ¬ ∃ v, (v,true) ∈ (c.curry i).support) (hx : x ∉ negSites c i) :
    rowFactors (pcrFeatures ι V F) c i x = 1 := by
  unfold rowFactors rowMonomial Finsupp.prod
  apply Finset.prod_eq_one
  rintro ⟨v,b⟩ hv
  cases b with
  | true => exact False.elim (hp ⟨v,hv⟩)
  | false =>
    have hne : x ≠ v := by
      rintro rfl
      exact hx (mem_negSites.mpr hv)
    simp [pcrFeatures,hne]

variable [Fintype ι] {C : Finset (PcrExp ι V)} {e t : ℕ}

theorem pcr_approx (F : Type) [Field F] (he : 1 ≤ e)
    (h : ∀ c ∈ C, #{i | big e c i} < t) (c : C) :
    Approx (fun _ : ι => Submodule.span F ({1} : Set (V → F))) e t (pcrDict F C c) := by
  refine ⟨_,h c.val c.property,?_⟩
  intro i hi
  by_cases hp : ∃ v, (v,true) ∈ (c.val.curry i).support
  · obtain ⟨v,hv⟩ := hp
    refine ⟨0, Submodule.zero_mem _, {v}, by simpa using he, ?_⟩
    exact fun _ hx => pcr_pos_zero F hv (fun heq => hx (mem_singleton.mpr heq))
  · have hsize : (negSites c.val i).card ≤ e := by
      exact le_of_not_gt fun hgt => hi (mem_filter.mpr ⟨mem_univ i,hp,hgt⟩)
    refine ⟨1, Submodule.subset_span (Set.mem_singleton _), negSites c.val i, hsize, ?_⟩
    exact fun _ hx => pcr_neg_one F hp hx

variable {F : Type} [Field F] {K : Family ι V}

/-- The simulation works for every line. No bound on the support of
the conclusion or on the size of the dictionary is required here. -/
theorem Pcr.derive {p : MvPolynomial (ι × V × Bool) F} (h : Pcr K C p) :
    Derive K (pcrDict F C) (read (pcrFeatures ι V F) p) := by
  induction h with
  | input h => exact .input h
  | linear a b _ _ ih jh =>
    rw [read_linear]
    exact .linear a b ih jh
  | @times f i l _ hs ih =>
    rw [read_X_mul]
    refine .times i _ ih (read_mem_products _ f _ ?_)
    exact fun c hc => ⟨⟨c,hs hc⟩,rfl⟩

theorem pcr_derive (h : PcrRefutation F K C) : Derive K (pcrDict F C) 1 := by
  simpa only [read_one] using Pcr.derive h

theorem pcr : PcrGoal := by
  intro ι V F _ _ K C e t he h
  exact ⟨pcr_approx F he h,pcr_derive⟩

end Ramsey.AdaptiveCode
