module
public import Ramsey.ReserveJanson.Approx
public import Ramsey.ReserveJanson.Columns
public import Ramsey.ReserveJanson.Sparse
public import Ramsey.ReserveJanson.Transport

/-! # Localisation returned to the original set of names -/

@[expose] public section
noncomputable section
open Finset Function Filter BinaryRamsey
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {m : ℕ} {ε a b δ : ℝ}

structure Accuracy (m : ℕ) (ε a b δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ a
  limit : a ≤ 1/4
  loss : 30*a ≤ ε
  input : 6*δ ≤ b
  size : 1 < (2 : ℝ)^m
  correction : 1 ≤ δ * ((2 : ℝ)^m - 1)
  choose : ∀ R : Forbidden (3*m) (Vertex m),
    ∃ e : Fin (3*m) → Fin (bucketSize m) → Vertex m, Injective (uncurry e) ∧
      (∑ i, ∑ j, |globalRates R i j - bucketRates R e i j|) ≤ δ * (m : ℝ)^2

theorem accuracy (hd : 0 < δ) (hs : δ ≤ a) (ha : a ≤ 1/4) (hl : 30*a ≤ ε)
    (hb : 6*δ ≤ b) : ∀ᶠ m : ℕ in atTop, Accuracy m ε a b δ := by
  have hn := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < 2 by norm_num)).eventually_ge_atTop (1/δ + 1)
  filter_upwards [hn, rates_limit hd, bucket_size] with m hm hr hq
  have ht : 1/δ ≤ (2 : ℝ)^m - 1 := by linarith only [hm]
  have hp : 1 < (2 : ℝ)^m := by linarith only [ht, show 0 < 1/δ by positivity]
  refine ⟨hd,hs,ha,hl,hb,hp,(div_le_iff₀' hd).mp ht,?_⟩
  intro R
  exact hr R (by simp [Vertex]) hq.2.1 hq.2.2.1

theorem mass_error {I : Type} [Fintype I] {D B : I → I → ℝ} {r : ℝ}
    (he : (∑ i, ∑ j, |D i j - B i j|) ≤ r) (U : Finset I) :
    |CoreCost.mass D U - CoreCost.mass B U| ≤ r := by
  have h₁ : |∑ i ∈ U, ∑ j ∈ U, (D i j - B i j)| ≤ r := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ he
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _)))
    exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => abs_nonneg _))
  simp only [sum_sub_distrib] at h₁
  rw [CoreCost.mass, CoreCost.mass, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h₁, (abs_nonneg _).trans h₁]

theorem Accuracy.full (h : Accuracy m ε a b δ) {R : Forbidden (3*m) (Vertex m)}
    (hv : volume R ≤ (1+3*δ) * (m : ℝ)^2 * ((2 : ℝ)^m)^2) :
    CoreCost.mass (globalRates R) univ ≤ (1+5*δ) * (m : ℝ)^2 := by
  let N := (2 : ℝ)^m
  have hn : 1 < N := h.size
  have hδ := h.pos
  have h₁ : N^2 ≤ (1+δ) * (N * (N-1)) := by
    have hc : 1 ≤ δ * (N - 1) := h.correction
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ N by positivity)]
  have h₂ : (1+3*δ) * (1+δ) ≤ 1+5*δ := by
    have hd : δ ≤ 1/4 := h.small.trans h.limit
    nlinarith
  rw [all_rate, show Fintype.card (Vertex m) = 2^m by simp [Vertex]]
  push_cast
  change volume R / (N * (N - 1)) ≤ _
  rw [div_le_iff₀ (by positivity)]
  apply hv.trans
  change (1+3*δ) * (m:ℝ)^2 * N^2 ≤ _
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1+3*δ) * (m : ℝ)^2)).trans
  linarith only [mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (m : ℝ)^2 * (N * (N-1)) by positivity)]

theorem Accuracy.outside (h : Accuracy m ε a b δ) {g : RG m}
    (d : Conditions m a b δ g) {R : Forbidden (3*m) (Vertex m)} {c : Bool}
    (ho : Opposite (edge g) c R) (hc : Covers R)
    (hv : volume R ≤ (1+3*δ) * (m : ℝ)^2 * ((2 : ℝ)^m)^2) :
    ∃ U : Finset (Position m), NearSize m a U ∧
      CoreCost.mass (globalRates R) univ - CoreCost.mass (globalRates R) U ≤
        3*a * (m : ℝ)^2 := by
  obtain ⟨e,hi,hr⟩ := h.choose R
  have hb : bucketCost R e ≤ (1+b) * (m : ℝ)^2 := by
    rw [← (rates R e).2.2.1]
    linarith only [h.full hv, (abs_le.mp (mass_error hr univ)).1,
      mul_le_mul_of_nonneg_right h.input (sq_nonneg (m : ℝ))]
  obtain ⟨U,hu,ht⟩ := d.localize c R e ho hc hi hb
  refine ⟨U,hu,?_⟩
  linarith only [ht,(abs_le.mp (mass_error hr univ)).2,(abs_le.mp (mass_error hr U)).1,
    mul_le_mul_of_nonneg_right h.small (sq_nonneg (m : ℝ))]

end Ramsey.ReserveJanson
