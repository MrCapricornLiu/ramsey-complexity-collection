module
public import Ramsey.Resilience

@[expose] public section

/-! # Lower bounds after editing up to ⌊N^(2-ε)⌋ unordered edges

Use a suffix of length ⌊ε m / 8⌋ for N = 2^m. The same event gives the three
lower bounds for every graph in the edit ball and every labeling. An edit
can create a homogeneous set, so the bounds are conditional on a refutation.
-/

noncomputable section
open scoped BigOperators Classical
open Filter Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024

open Ramsey.Parity (editLimit editT)

variable {m b a : ℕ} {ε δ : ℝ}

/-- The event with the three coefficients measured against m². -/
def EditBounds (ε : ℝ) (a : ℕ) (Cpc Caff Cwide : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∀ H : SimpleGraph (Vertex m), Edit ⌊((2 : ℝ) ^ m) ^ (2 - ε)⌋₊ G H →
    ∀ u : Equiv.Perm (Vertex m), ∀ g : RG m, simple g = reindex u H →
      (∀ (F : Type) [Field F], ∀ D, PC (ramseyInputs (Positions m) F g) D 1 →
        Cpc * (m : ℝ) ^ 2 ≤ D) ∧
      (∀ n, Parity.Refutation (Parity.leaf (Positions m) g) n →
        Real.exp (Caff * (m : ℝ) ^ 2) ≤ 2 * (n : ℝ)) ∧
      (∀ s n, Parity.DepthFour (Parity.leaf (Positions m) g) a s n →
        Real.exp (Cwide * (m : ℝ) ^ 2) ≤ 4 * (s : ℝ))

theorem suffix_bounds (hp : 0 < ε) (he : ε ≤ 1)
    (hlarge : 2 ^ 81 / ε ^ 2 ≤ (m : ℝ)) :
    let b := ⌊ε * (m : ℝ) / 8⌋₊
    8 * b ≤ m ∧ 2 ^ 73 * m ≤ b ^ 2 ∧
      ε ^ 2 / 256 * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 ∧
      ⌊((2 : ℝ) ^ m) ^ (2 - ε)⌋₊ ≤ editLimit m b := by
  intro b
  have hsize : (2 : ℝ) ^ 81 ≤ ε ^ 2 * m := (div_le_iff₀' (by positivity)).mp hlarge
  have hlin : 16 ≤ ε * m := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    linarith only [hsize, mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg m)]
  have hhi : (b : ℝ) ≤ ε * m / 8 := Nat.floor_le (by positivity)
  have hlo : ε * m / 16 ≤ (b : ℝ) := by
    have h : ε * m / 8 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h, hlin]
  have hsq : ε ^ 2 / 256 * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by
    rw [show ε ^ 2 / 256 * (m : ℝ) ^ 2 = (ε * m / 16) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hlo 2
  have hm : 8 * b ≤ m := by
    have hr : 8 * (b : ℝ) ≤ m := by
      linarith only [hhi, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg m)]
    exact_mod_cast hr
  refine ⟨hm, ?_, hsq, ?_⟩
  · have hr : 2 ^ 73 * (m : ℝ) ≤ (b : ℝ) ^ 2 := by
      linarith only [hsq, mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg m)]
    exact_mod_cast hr
  · apply Nat.floor_le_of_le
    unfold editLimit
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) (2 * m - 8 * b)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_sub (by omega : 8 * b ≤ 2 * m)]
    push_cast
    linarith only [hhi]

theorem suffix_degree (hb : 512 ≤ b) : b ^ 2 ≤ 512 * threshold b := by
  have hx : b ≤ 16 * (b / 8) := by omega
  have hy : b ≤ 32 * (b / 32 + 1) := by omega
  unfold threshold
  nlinarith only [Nat.mul_le_mul hx hy]

private theorem affine_exponent (hδ : 0 < δ) (hm : 1 ≤ m) (hb : 512 ≤ b)
    (hs : δ * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2) :
    (δ / 4096) ^ 2 / 64 * (m : ℝ) ^ 2 ≤
      (editT b : ℝ) ^ 2 / (16 * (3 * (m : ℝ) ^ 2 + 1)) := by
  have h : b ^ 2 ≤ 4096 * editT b := by
    have hbig : 4096 ≤ b ^ 2 := by nlinarith
    unfold editT
    omega
  have ht : δ / 4096 * (m : ℝ) ^ 2 ≤ (editT b : ℝ) := by
    have hr : (b : ℝ) ^ 2 ≤ 4096 * (editT b : ℝ) := by exact_mod_cast h
    linarith only [hs, hr]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (δ / 4096) ^ 2 / 64 * (m : ℝ) ^ 2 * (16 * (4 * (m : ℝ) ^ 2)) := by
      have hone : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
      gcongr
      linarith
    _ = (δ / 4096 * (m : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht 2

private theorem wide_exponent {g : RG m} (h : Parity.WideBounds m b g)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : 1 ≤ a) (ha' : a ≤ m)
    (hb : 512 ≤ b) (hm : 8 * b ≤ m) (hk : 2 ^ 73 * m ≤ b ^ 2)
    (hs : δ * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2) {s n : ℕ}
    (π : Parity.DepthFour (Parity.leaf (Positions m) g) a s n) :
    Real.exp ((δ / 2 ^ 76) ^ a * δ / (2 ^ 72 * (a : ℝ)) * (m : ℝ) ^ 2) ≤
      4 * (s : ℝ) := by
  let t := b ^ 2 / (2 ^ 70 * a)
  let z := δ / 2 ^ 76
  have hlt : b ^ 2 < 2 ^ 70 * (t * a) + 2 ^ 70 * a := by
    rw [Nat.mul_left_comm]
    exact Nat.lt_div_mul_add (by positivity)
  have hlo : b ^ 2 ≤ 2 ^ 71 * (t * a) := by omega
  have hhi : 2 ^ 70 * (t * a) ≤ b ^ 2 := by
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have hdeg : 2 * m + 1 ≤ 2 * (t * a) := by omega
  have hth : 6 * (t * a) < threshold b := by
    have := suffix_degree hb
    omega
  have hj : 2 ^ 64 * (t * a) ≤ 3 * m * b := by
    have hsq : b ^ 2 ≤ 3 * m * b := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 / 4 := by unfold z; linarith only [hδ']
  have hr : δ * (m : ℝ) ^ 2 ≤ 2 ^ 71 * (↑(t * a) : ℝ) :=
    hs.trans (by exact_mod_cast hlo)
  have ht : 8 * z * (3 * (m : ℝ) ^ 2 + 1) ≤ ↑(t * a) := by
    have hone : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast ha.trans ha')
    unfold z
    linarith only [hr, mul_le_mul_of_nonneg_left hone hδ.le]
  refine (Real.exp_le_exp.mpr ?_).trans (h a t z ha hdeg hth hj hz hz' ht s n π)
  change z ^ a * δ / (2 ^ 72 * (a : ℝ)) * (m : ℝ) ^ 2 ≤ z ^ a * t / 2
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Nat.cast_mul] at hr
  linarith only [mul_le_mul_of_nonneg_left hr (pow_nonneg hz.le a)]

/-- Every choice of the bottom degree works on the same test event. -/
theorem edit_of_event (hp : 0 < ε) (he : ε ≤ 1) (ha : 1 ≤ a)
    (ha' : a ≤ m) (hlarge : 2 ^ 81 / ε ^ 2 ≤ (m : ℝ)) {G : SimpleGraph (Vertex m)}
    (hgood : Resilient ⌊ε * (m : ℝ) / 8⌋₊ G ∧ WideResilient ⌊ε * (m : ℝ) / 8⌋₊ G) :
    let δ := ε ^ 2 / 256
    EditBounds ε a (δ / 512) ((δ / 4096) ^ 2 / 64)
      ((δ / 2 ^ 76) ^ a * δ / (2 ^ 72 * (a : ℝ))) G := by
  intro δ
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by unfold δ; nlinarith
  let b := ⌊ε * (m : ℝ) / 8⌋₊
  obtain ⟨hm, hk, hs, hed⟩ := suffix_bounds hp he hlarge
  change 2 ^ 73 * m ≤ b ^ 2 at hk
  change δ * (m : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 at hs
  have hb : 512 ≤ b := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_left h.le 2
    omega
  intro H hGH u g hg
  have hed' : Edit (editLimit m b) G H := le_trans hGH hed
  obtain ⟨hpc, haff⟩ := hgood.1 H hed' u g hg
  refine ⟨?_, ?_, fun _ _ π =>
    wide_exponent (hgood.2 H hed' u g hg) hδ hδ' ha ha' hb hm hk hs π⟩
  · intro F _ D π
    have hd : threshold b ≤ D := le_of_not_gt fun h => hpc F D h π
    have hr : (b : ℝ) ^ 2 ≤ 512 * (D : ℝ) := by
      exact_mod_cast (suffix_degree hb).trans (Nat.mul_le_mul_left _ hd)
    linarith only [hs, hr]
  · intro n π
    exact (Real.exp_le_exp.mpr (affine_exponent hδ (ha.trans ha') hb hs)).trans (haff n π)

/-- Explicit constants for all positive widths up to m. -/
theorem edit_epsilon_explicit (hp : 0 < ε) (he : ε ≤ 1) (ha : 1 ≤ a)
    (ha' : a ≤ m) (hlarge : 2 ^ 81 / ε ^ 2 ≤ (m : ℝ)) :
    let δ := ε ^ 2 / 256
    (𝔼 G : SimpleGraph (Vertex m), flag (¬EditBounds ε a (δ / 512) ((δ / 4096) ^ 2 / 64)
      ((δ / 2 ^ 76) ^ a * δ / (2 ^ 72 * (a : ℝ))) G)) ≤ (1 / 2 : ℝ) ^ m := by
  intro δ
  obtain ⟨hm, hk, _, _⟩ := suffix_bounds hp he hlarge
  have hb : 512 ≤ ⌊ε * (m : ℝ) / 8⌋₊ := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_left h.le 2
    omega
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_)
    (resilience_wide hb hm (by omega))
  exact fun hbad hgood => hbad (edit_of_event hp he ha ha' hlarge hgood)

/-- For fixed ε and bottom width, the failure probability is at most 2⁻ᵐ
for all sufficiently large m, simultaneously over all edits and labelings. -/
theorem edit_epsilon {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 1) {a : ℕ} (ha : 1 ≤ a) :
    ∃ Cpc Caff Cwide : ℝ, 0 < Cpc ∧ 0 < Caff ∧ 0 < Cwide ∧
      ∀ᶠ m : ℕ in atTop, (𝔼 G : SimpleGraph (Vertex m),
        flag (¬EditBounds ε a Cpc Caff Cwide G)) ≤ (1 / 2 : ℝ) ^ m := by
  let δ := ε ^ 2 / 256
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ / 512, (δ / 4096) ^ 2 / 64, (δ / 2 ^ 76) ^ a * δ / (2 ^ 72 * (a : ℝ)),
    by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop ⌈2 ^ 81 / ε ^ 2⌉₊] with m ha' hm
  exact edit_epsilon_explicit hp he ha ha' ((Nat.le_ceil _).trans (by exact_mod_cast hm))

end BinaryRamsey
