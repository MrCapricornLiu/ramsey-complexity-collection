module
public import Ramsey.Transversal.SamplingGoal

/-! # Mass, smoothed entropy, and clipping -/
@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Ramsey.Transversal

variable {V : Type} [Fintype V] {n k K : ℕ} {m κ δ ρ U : ℝ}

def mass (w : V → ℝ) : ℝ := ∑ x, w x
def normalize (w : V → ℝ) (x : V) : ℝ := w x / mass w
def within (U : ℝ) (w : V → ℝ) : Prop := ∀ x, 0 ≤ w x ∧ w x ≤ U
def smooth (n : ℕ) (u : ℝ) : ℝ := log (1+n*u) / log n
def entropy (κ : ℝ) (w : V → ℝ) : ℝ :=
  (∑ x, w x * smooth (Fintype.card V) (w x)) + (1-κ/8)*(1-mass w)
def clipped (U : ℝ) (w : V → ℝ) : V → ℝ := fun x => min U (w x)

namespace Control

variable (C : Control n k K m κ δ ρ U)
include C

lemma natural : 1 < (n:ℝ) := by exact_mod_cast C.many
lemma n_pos : 0 < (n:ℝ) := zero_lt_one.trans C.natural
lemma log_pos : 0 < log n := Real.log_pos C.natural
lemma m_pos : 0 < m := zero_lt_one.trans_le C.m_one
lemma U_pos : 0 < U := (one_div_pos.mpr C.n_pos).trans_le C.start
lemma U_le : U ≤ 1 := C.cap.trans
  ((div_le_one (by have := C.size; positivity)).mpr
    (C.le.trans (show 1 ≤ (K:ℝ) by exact_mod_cast C.size)))

lemma smooth_box {u : ℝ} (h : 0 ≤ u ∧ u ≤ U) : 0 ≤ smooth n u ∧ smooth n u ≤ 2 := by
  have hp := C.log_pos
  unfold smooth
  refine ⟨div_nonneg (log_nonneg (by nlinarith [h.1])) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  have hn : (2:ℝ) ≤ n := by exact_mod_cast C.many
  have hx := mul_le_mul_of_nonneg_left (h.2.trans C.U_le) C.n_pos.le
  have hh : 1+(n:ℝ)*u ≤ n^2 := by nlinarith
  simpa using (log_le_log (by nlinarith [h.1]) hh).trans (log_pow _ _).le

omit [Fintype V] in
lemma clipped_within {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) : within U (clipped U w) :=
  fun x => ⟨le_min C.U_pos.le (hw x), min_le_left _ _⟩

lemma dist {w : V → ℝ} (hw : within U w) (hm : κ ≤ mass w) : Dist K (normalize w) := by
  have hp := C.pos.trans_le hm
  have hk : (0:ℝ) < K := by have := C.size; positivity
  constructor
  · unfold normalize
    rw [← sum_div]
    exact div_self hp.ne'
  · intro x
    refine ⟨div_nonneg (hw x).1 hp.le, (div_le_div_iff₀ hp hk).mpr ?_⟩
    rw [one_mul]
    exact ((le_div_iff₀ hk).mp ((hw x).2.trans C.cap)).trans hm

lemma clip_single (u : ℝ) :
    min U u * smooth n (min U u) - (1-κ/8)*min U u ≤
      u * smooth n u - (1-κ/8)*u := by
  rcases le_total u U with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h,mul_comm (1-κ/8) U,
    mul_comm (1-κ/8) u, ← mul_sub,← mul_sub]
  have hp := mul_pos C.n_pos C.U_pos
  have hm : 1-κ/8 ≤ smooth n U := (le_div_iff₀ C.log_pos).mpr
    (C.slope.trans (log_le_log hp (by linarith)))
  have hs : smooth n U ≤ smooth n u :=
    div_le_div_of_nonneg_right (log_le_log (by linarith)
      (add_le_add_right (mul_le_mul_of_nonneg_left h C.n_pos.le) _)) C.log_pos.le
  exact mul_le_mul h (sub_le_sub hs le_rfl) (sub_nonneg.mpr hm) (C.U_pos.le.trans h)

end Control
end Ramsey.Transversal
