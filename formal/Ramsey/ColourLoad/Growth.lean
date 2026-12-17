module
public import Ramsey.ColourLoad.Finish

/-! # Growing sequences through a pair, grouped by overlap size -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
variable {n t p : ℕ} {U e S : Site n}

/-- Only steps introducing at least one new point are counted. -/
def grow (t : ℕ) (e U : Site n) : Finset (Site n) :=
  (allSets t n).filter fun S => e ∈ pairs (S ∩ U) ∧ (S ∩ U).card < t

theorem mem_grow : S ∈ grow t e U ↔
    S.card = t ∧ e ∈ pairs (S ∩ U) ∧ (S ∩ U).card < t := by
  simp [grow]

structure Prefix (t : ℕ) (e U : Site n) (p : ℕ) : Prop where
  edge : e ∈ pairs U
  size : U.card + p*t ≤ t^2 + 2

theorem Prefix.start (t : ℕ) (h : e ∈ pairs (univ : Site n)) : Prefix t e e t := by
  have he := (mem_powersetCard.mp h).2
  refine ⟨mem_powersetCard.mpr ⟨Subset.refl _,he⟩,?_⟩
  rw [he,pow_two,Nat.add_comm]

theorem Prefix.more (h : Prefix t e U (p+1)) (hs : S ∈ grow t e U) :
    Prefix t e (U ∪ S) p := by
  refine ⟨powersetCard_mono subset_union_left h.edge,?_⟩
  have hu := card_union_le U S
  have hl := h.size
  rw [Nat.add_mul,one_mul] at hl
  have ht := (mem_grow.mp hs).1
  omega

theorem Prefix.bound (h : Prefix t e U p) : U.card ≤ t^2 + 2 :=
  le_trans (Nat.le_add_right _ _) h.size

theorem grow_join (hs : S ∈ grow t e U) : e ⊆ S ∩ U :=
  (mem_powersetCard.mp (mem_grow.mp hs).2.1).1

theorem grow_pair (hs : S ∈ grow t e U) : e ∈ pairs S :=
  powersetCard_mono inter_subset_left (mem_grow.mp hs).2.1

theorem grow_rebuild (hs : S ∈ grow t e U) : (S \ U) ∪ ((S ∩ U) \ e ∪ e) = S := by
  rw [sdiff_union_of_subset (grow_join hs),sdiff_union_inter]

def portion (t : ℕ) (e U : Site n) (k : ℕ) :=
  (grow t e U).filter fun S => (S ∩ U).card = k

end

section
variable {n t p : ℕ} {U e S : Site n}

theorem portion_count (h : Prefix t e U p) (k : ℕ) :
    ((portion t e U k).card:ℝ) ≤ growth t n k := by
  let f (S : Site n) := ((S ∩ U) \ e,S \ U)
  let D := U.powersetCard (k-2) ×ˢ (univ : Site n).powersetCard (t-k)
  have hf : Set.MapsTo f (↑(portion t e U k)) (↑D) := by
    intro S hs
    obtain ⟨hs,hk⟩ := mem_filter.mp hs
    have ht := (mem_grow.mp hs).1
    have he := (mem_powersetCard.mp h.edge).2
    apply mem_product.mpr
    constructor
    · apply mem_powersetCard.mpr
      exact ⟨sdiff_subset.trans inter_subset_right,
        by rw [card_sdiff_of_subset (grow_join hs),hk,he]⟩
    · apply mem_powersetCard.mpr
      have hc := card_sdiff_add_card_inter S U
      exact ⟨subset_univ _,by change (S \ U).card = t-k; omega⟩
  have hi : Set.InjOn f (↑(portion t e U k)) := by
    intro S hs T ht he
    have hh := congrArg (fun z : Site n × Site n => z.2 ∪ (z.1 ∪ e)) he
    unfold f at hh
    dsimp only at hh
    rwa [grow_rebuild (mem_filter.mp hs).1,grow_rebuild (mem_filter.mp ht).1] at hh
  have hc := card_le_card_of_injOn f hf hi
  unfold D at hc
  rw [card_product,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin] at hc
  unfold growth
  exact_mod_cast hc.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose (k-2) h.bound))

theorem portion_sum (h : Prefix t e U p) (k : ℕ) (f : Site n → ℝ) {c : ℝ}
    (hc : 0 ≤ c)
    (hf : ∀ S ∈ portion t e U k, 0 ≤ f S ∧ growth t n k * f S ≤ c) :
    (∑ S ∈ portion t e U k, f S) ≤ c := by
  rcases (portion t e U k).eq_empty_or_nonempty with he|he
  · rwa [he,sum_empty]
  obtain ⟨S,hs,hm⟩ := exists_max_image _ f he
  apply le_trans (sum_le_card_nsmul _ _ _ hm)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (portion_count h k) (hf S hs).1).trans (hf S hs).2

theorem grow_sum (h : Prefix t e U p) (f : Site n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ S ∈ grow t e U, 0 ≤ f S ∧ growth t n (S ∩ U).card * f S ≤ c) :
    (∑ S ∈ grow t e U, f S) ≤ t*c := by
  have hm (S) (hs : S ∈ grow t e U) : (S ∩ U).card ∈ range t :=
    mem_range.mpr (mem_grow.mp hs).2.2
  rw [← sum_fiberwise_of_maps_to hm]
  have hk (k : ℕ) : (∑ S ∈ portion t e U k, f S) ≤ c := by
    apply portion_sum h k f hc
    intro S hs
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    rw [← he]
    exact hf S hs
  apply le_trans (sum_le_sum (s:=range t) fun k _ => hk k)
  rw [sum_const,card_range,nsmul_eq_mul]

end

section
variable {n t p : ℕ} {U e S : Site n}

def walk (t : ℕ) (e : Site n) (f : Site n → Site n → ℝ) : ℕ → Site n → ℝ :=
  Nat.rec (motive := fun _ => Site n → ℝ) (fun _ => 1)
    (fun _ prev U => ∑ S ∈ grow t e U, f U S * prev (U ∪ S))

theorem walk_zero (t : ℕ) (e : Site n) (f : Site n → Site n → ℝ) (U : Site n) :
    walk t e f 0 U = 1 := rfl

theorem walk_succ (t : ℕ) (e : Site n) (f : Site n → Site n → ℝ) (p : ℕ) (U : Site n) :
    walk t e f (p+1) U = ∑ S ∈ grow t e U, f U S * walk t e f p (U ∪ S) := rfl

theorem walk_nn (t : ℕ) (e : Site n) {f : Site n → Site n → ℝ}
    (hf : ∀ U S, 0 ≤ f U S) (p : ℕ) (U : Site n) :
    0 ≤ walk t e f p U := by
  induction p generalizing U with
  | zero => simp [walk_zero]
  | succ p ih =>
    rw [walk_succ]
    exact sum_nonneg fun _ _ => mul_nonneg (hf _ _) (ih _)

theorem walk_lower {f : Site n → Site n → ℝ} (hf : ∀ U S, 0 ≤ f U S)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ U, Prefix t e U 0 → c ≤ ∑ S ∈ grow t e U, f U S)
    (hp : Prefix t e U p) : c^p ≤ walk t e f p U := by
  induction p generalizing U with
  | zero => simp [walk_zero]
  | succ p ih =>
    have hu : Prefix t e U 0 := ⟨hp.edge,by simpa using hp.bound⟩
    rw [walk_succ,pow_succ']
    apply le_trans (mul_le_mul_of_nonneg_right (hstep U hu) (pow_nonneg hc _))
    rw [sum_mul]
    exact sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (ih (hp.more hs)) (hf _ _)

end



end Ramsey.ColourLoad
