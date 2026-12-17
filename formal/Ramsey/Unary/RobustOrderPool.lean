module
public import Ramsey.Unary.EditGoal
public import Ramsey.Unary.Transport

/-! # Ordered pools avoiding vertices incident to many deleted edges -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary

variable {V ι : Type} [Fintype V] {R H : V → V → Prop} {ε : ℝ}

def orderLossCap (n : ℕ) (ε : ℝ) : ℕ := ⌊4 * (n : ℝ)^(1-ε)⌋₊

/-- Vertices lost as common-neighbor candidates when the test contains u. -/
def lostAt (R H : V → V → Prop) (u : V) : Finset V :=
  univ.filter fun v => v ≠ u ∧ R v u ∧ ¬ H v u

private theorem mem_lostAt {v u : V} (hne : v ≠ u) (hr : R v u) (hh : ¬ H v u) :
    v ∈ lostAt R H u :=
  mem_filter.mpr ⟨mem_univ _,hne,hr,hh⟩

/-- Incidence counting pays twice per unordered pair. Outside the exceptional set
each test vertex costs at most the specified number of candidates. -/
theorem Loss.order_exceptional (h : Loss ε R H) (hn : 1 ≤ Fintype.card V) :
    ∃ M : Finset V, 2*M.card ≤ Fintype.card V ∧
      ∀ u ∉ M, (lostAt R H u).card ≤ orderLossCap (Fintype.card V) ε := by
  obtain ⟨E, hE, hpair, hcover⟩ := h.2.2
  let n := Fintype.card V
  let L := orderLossCap n ε
  let deg (u : V) := (E.filter fun A => u ∈ A).card
  let M := univ.filter fun u => L < deg u
  have hinc : M.card * (L+1) ≤ E.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun u (A : Finset V) => u ∈ A)
    · intro u hu
      exact (mem_filter.mp hu).2
    · intro A hA
      refine (card_le_card ?_).trans (hpair A hA).le
      exact fun u hu => (mem_filter.mp hu).2
  refine ⟨M, ?_, ?_⟩
  · have hp : (0:ℝ) < n := by exact_mod_cast hn
    let z := (n:ℝ)^(1-ε)
    have hz : 0 < z := Real.rpow_pos_of_pos hp _
    have he : (E.card:ℝ) ≤ n*z := by
      change (E.card:ℝ) ≤ (n:ℝ)^(2-ε) at hE
      rw [show (2:ℝ)-ε = 1+(1-ε) by ring, Real.rpow_add hp, Real.rpow_one] at hE
      exact hE
    have hmass : (M.card:ℝ) * (4*z) ≤ (E.card:ℝ) * 2 := calc
      _ ≤ (M.card:ℝ) * ((L:ℝ)+1) :=
        mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (4*z)).le (by positivity)
      _ ≤ _ := by exact_mod_cast hinc
    have hhalf : 2*(M.card:ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ hz
      linarith
    exact_mod_cast hhalf
  · intro u hu
    have hd : deg u ≤ L := le_of_not_gt fun he => hu (mem_filter.mpr ⟨mem_univ _,he⟩)
    apply le_trans _ hd
    refine card_le_card_of_injOn (fun v => ({v,u} : Finset V)) ?_ ?_
    · intro v hv
      obtain ⟨_, _, hr, hh⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hcover _ _ hr hh, by simp⟩
    · intro v hv w _ hVW
      change ({v,u} : Finset V) = {w,u} at hVW
      have hmem : v ∈ ({w,u} : Finset V) := by rw [← hVW]; simp
      exact (show v = w ∨ v = u by simpa using hmem).resolve_right (mem_filter.mp hv).2.1

/-- Remove the lost candidates for the test vertices not covered by the new fill.
Tests may contain retired or exceptional vertices. -/
theorem Many.fill_after_loss [DecidableEq V] {A : ι → V → Prop} {Z M : Finset V} {w D D' L : ℕ}
    (hm : Many (fill R Z) A w D') (hd : ∀ u ∉ M, (lostAt R H u).card ≤ L)
    (hbudget : D + w*L ≤ D') : Many (fill H (Z ∪ M)) A w D := by
  intro i W hw
  obtain ⟨U, hu, hall⟩ := hm i W hw
  let T := (W \ M).biUnion (lostAt R H)
  have ht : T.card ≤ w*L :=
    (card_biUnion_le_card_mul (W \ M) (lostAt R H) L
      (fun u hu => hd u (mem_sdiff.mp hu).2)).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hw))
  refine ⟨U \ T, ?_, ?_⟩
  · have hsum := card_sdiff_add_card_inter U T
    have hsub : (U ∩ T).card ≤ T.card := card_le_card inter_subset_right
    omega
  · intro v hv
    obtain ⟨hvU, hvT⟩ := mem_sdiff.mp hv
    obtain ⟨ha, hr⟩ := hall v hvU
    refine ⟨ha, ?_⟩
    intro u hu
    obtain ⟨hne, hvz | huz | hr'⟩ := hr u hu
    · exact ⟨hne, .inl (mem_union_left _ hvz)⟩
    · exact ⟨hne, .inr (.inl (mem_union_left _ huz))⟩
    · by_cases hum : u ∈ M
      · exact ⟨hne, .inr (.inl (mem_union_right _ hum))⟩
      refine ⟨hne, .inr (.inr ?_)⟩
      by_contra hh
      exact hvT (mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨hu,hum⟩, mem_lostAt hne hr' hh⟩)

/-- Order the nonexceptional vertices by the given order and take consecutive pools. -/
theorem ordered_pools_avoiding [LinearOrder V] {k a : ℕ} (M : Finset V)
    (hn : k*a ≤ Fintype.card V - M.card) :
    ∃ B : Fin k → Finset V, (∀ i, a ≤ (B i).card) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i < j → ∀ u v, u ∈ B i → v ∈ B j → u < v) ∧
      ∀ i v, v ∈ B i → v ∉ M := by
  let S := univ \ M
  have hS : k*a ≤ Fintype.card S := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ M), card_univ]
    exact hn
  obtain ⟨B, hs, hd, ho⟩ := ordered_pools hS
  refine ⟨fun i => (B i).image Subtype.val, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [card_image_of_injective _ Subtype.val_injective]
    exact hs i
  · intro i j hij
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,he⟩ := mem_image.mp hw
    exact disjoint_left.mp (hd i j hij) hx ((Subtype.ext he : y = x) ▸ hy)
  · intro i j hij u v hu hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ho i j hij x y hx hy
  · intro i v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp x.property).2

end Ramsey.Unary
