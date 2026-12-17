module
public import Ramsey.ColourLoad.Growth

/-! # Large individual loads force large growing moments -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
variable {n t r : ℕ} {U e S : Site n} {P : Plan t r n}
    {x : Data t r n} {y : Paint n}

theorem not_grow_subset (h : Prefix t e U 0) (hs : S.card = t) (he : e ∈ pairs S)
    (hn : S ∉ grow t e U) : S ⊆ U := by
  have hpair : e ∈ pairs (S ∩ U) := by
    rw [← pair_inter]
    exact mem_inter.mpr ⟨he,h.edge⟩
  have hge : S.card ≤ (S ∩ U).card := by
    rw [hs]
    exact le_of_not_gt fun hc => hn (mem_grow.mpr ⟨hs,hpair,hc⟩)
  have heq := eq_of_subset_of_card_le inter_subset_left hge
  exact heq ▸ (inter_subset_right (s₁:=S) (s₂:=U))

theorem split_weight (ha : Admissible P) (h : Prefix t e U 0) (hs : S ∈ allSets t n)
    (x : Data t r n) (y : Paint n) :
    through P e x y S ≤ (if S ∈ grow t e U then through P e x y S else 0)
      + if S ⊆ U then unitCost t else 0 := by
  by_cases hg : S ∈ grow t e U
  · rw [ite_eq_left hg]
    apply le_add_of_nonneg_right
    split
    · exact (unitCost_pos _).le
    exact le_rfl
  rw [ite_eq_right hg,zero_add]
  by_cases hsu : S ⊆ U
  · rw [ite_eq_left hsu]
    exact through_bound ha (mem_allSets.mp hs) _ _ _
  have hh : ¬(Ordinary P x y S ∧ e ∈ fresh P x S) :=
    fun hv => hsu (not_grow_subset h (mem_allSets.mp hs) (mem_sdiff.mp hv.2).1 hg)
  rw [through,mark_not hh,zero_mul,ite_eq_right hsu]

theorem inside_count (h : Prefix t e U 0) :
    (((allSets t n).filter (fun S => S ⊆ U)).card:ℝ) ≤ ((t:ℝ)^2+2)^t := by
  have hsub : (allSets t n).filter (fun S => S ⊆ U) ⊆ U.powersetCard t := by
    intro S hs
    have he := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨he.2,mem_allSets.mp he.1⟩
  have hc := card_le_card hsub
  rw [card_powersetCard] at hc
  exact_mod_cast hc.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h.bound _))

end

section
variable {n t r : ℕ} {U e : Site n} {P : Plan t r n}
    {x : Data t r n} {y : Paint n}

theorem load_split (a : Large t) (ha : Admissible P) (h : Prefix t e U 0)
    (x : Data t r n) (y : Paint n) :
    load P e x y ≤ (∑ S ∈ grow t e U, through P e x y S) + budget t / 2 := by
  apply le_trans (sum_le_sum fun S hs => split_weight ha h hs x y)
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  have he : (allSets t n).filter (fun S => S ∈ grow t e U) = grow t e U := by
    ext S
    rw [mem_filter]
    exact and_iff_right_of_imp (fun hm => (mem_filter.mp hm).1)
  rw [he,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (inside_count h)
    (unitCost_pos _).le).trans a.prefix_cap)

def trials (P : Plan t r n) (e : Site n) (x : Data t r n) (y : Paint n) :=
  walk t e (fun _ => through P e x y)

theorem trials_nn (P : Plan t r n) (e : Site n) (x : Data t r n) (y : Paint n)
    (p : ℕ) (U : Site n) : 0 ≤ trials P e x y p U :=
  walk_nn _ _ (fun _ _ => through_nn _ _ _ _ _) _ _

theorem trials_large (a : Large t) (ha : Admissible P) (he : e ∈ pairs (univ : Site n))
    (hl : budget t < load P e x y) :
    (budget t / 2)^t ≤ trials P e x y t e := by
  apply walk_lower (fun _ _ => through_nn _ _ _ _ _) (half_pos (budget_pos a.t0)).le
    _ (Prefix.start _ he)
  intro U h
  linarith [load_split a ha h x y]

def penalty (P : Plan t r n) (x : Data t r n) (y : Paint n) : ℝ :=
  price t ^ t * ∑ e ∈ pairs (univ : Site n), trials P e x y t e

theorem penalty_nn (a : Large t) (P : Plan t r n) (x : Data t r n) (y : Paint n) :
    0 ≤ penalty P x y :=
  mul_nonneg (pow_nonneg (price_pos a.t0).le t)
    (sum_nonneg fun _ _ => trials_nn _ _ _ _ _ _)

theorem loads_of_penalty (a : Large t) (ha : Admissible P)
    (hp : penalty P x y < 1) : ∀ e ∈ pairs (univ : Site n), load P e x y ≤ budget t := by
  intro e he
  by_contra! hl
  have hh := (trials_large a ha he hl).trans
    (single_le_sum (f:=fun i => trials P i x y t i) (fun _ _ => trials_nn _ _ _ _ _ _) he)
  have hcost : 1 ≤ penalty P x y := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (pow_nonneg (price_pos a.t0).le t))
    rw [← mul_pow,price_budget a.t0,one_pow]
  exact hp.not_ge hcost

end



end Ramsey.ColourLoad
