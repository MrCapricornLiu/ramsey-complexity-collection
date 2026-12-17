module
public import Ramsey.ExactSimulation

@[expose] public section

/-! # Contraction for bounded-degree factors under finite stability

If P has degree at most r, then a witness Pgf with f of degree at most
k has degree at most r+w+k. The only additional factor used for closure
has degree at most w. The errors need only persist on the given layer.
-/

noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

variable {σ : Type} {J A R : Space σ} {P q : Func σ} {D r w k t : ℕ} {z : ℝ}

/-- A complementary factor preserves the old kernel on the admissible layer. -/
theorem Stable.wide_step (hJ : Stable J D) (hA : A ≤ V σ w) (hp : P ∈ V σ r)
    (hd : r + w + k + w ≤ D) (hq : q ∈ A) :
    V σ k ⊓ errors J A P ≤ errors J A (P * (1+q)) := by
  intro f hf
  apply errors_mem.mpr
  intro g hg
  rw [show P*(1+q)*g*f = P*g*f*(1+q) by ring]
  exact hJ.mul (mul_V (mul_V hp (hA hg)) hf.1)
    ((V σ w).add_mem (one_V _ _) (hA hq)) (errors_mem.mp hf.2 g hg) hd

variable [Fintype σ]

/-- Pairing works on every subspace of the low-degree layer. -/
theorem Stable.wide_pairing (hJ : Stable J D) (hA : A ≤ V σ w) (hp : P ∈ V σ r)
    (hR : R ≤ V σ k) (hd : r + w + k + w ≤ D) :
    qr R (errors J A P) ≤
      2 * (𝔼 q : A, qr (R.map (mulOp q.val)) (errors J A P)) := by
  have closed : ∀ u q : A, ∀ f ∈ R, P*u.val*f ∈ J → P*u.val*(q.val*f) ∈ J := by
    intro u q f hf h
    rw [show P*u.val*(q.val*f) = P*u.val*f*q.val by ring]
    exact hJ.mul (mul_V (mul_V hp (hA u.property)) (hR hf)) (hA q.property) h hd
  simpa only [qr_comap] using rank_pairing J A R P closed

/-- Multiplication by q shifts the domain up by w. The old kernel and
the shifted domain are both inside the kernel for the new product. -/
theorem Stable.wide_drop (hJ : Stable J D) (hA : A ≤ V σ w) (hp : P ∈ V σ r)
    (hd : r + w + (k+w) + w ≤ D) :
    (𝔼 q : A, cost J A (P * (1+q.val)) (k+w)) ≤
      cost J A P (k+w) - cost J A P k / 2 := by
  have gain (q : A) : qr ((V σ k).map (mulOp q.val)) (errors J A P) ≤
      cost J A P (k+w) - cost J A (P * (1+q.val)) (k+w) := by
    unfold cost
    rw [← qr_inf_eq_sub (hJ.wide_step hA hp hd q.property)]
    exact qr_mono _ (wide_shift P hA q.property J k)
  have h₁ := hJ.wide_pairing hA hp (le_refl (V σ k)) (by omega)
  have h₂ := Finset.expect_le_expect (s := Finset.univ) (fun q _ => gain q)
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at h₂
  change cost J A P k ≤ _ at h₁
  linarith

/-- The empty product starts at a cost bounded by the rank modulo J. -/
theorem Stable.wide_start (hJ : Stable J D) (hA : A ≤ V σ w) (hd : k+w ≤ D) :
    cost J A 1 k ≤ qr (V σ k) J := by
  have hk : V σ k ⊓ J ≤ errors J A 1 := by
    intro f hf
    apply errors_mem.mpr
    intro g hg
    rw [one_mul,mul_comm]
    exact hJ.mul hf.1 (hA hg) hf.2 hd
  have h := qr_inf_eq_sub hk
  exact sub_nonneg.mp (h ▸ qr_nonneg _ _)

/-- Choose one factor using the expected cost over the finitely many
layers. Only the last layer contributes a truncation term. -/
theorem Stable.wide_next (hJ : Stable J D) (hA : A ≤ V σ w) (hp : P ∈ V σ r)
    (hd : r + w + t*w + w ≤ D) (hz : 0 ≤ z) :
    ∃ q : A, wideCost J A (P*(1+q.val)) w t z ≤
      (1-z^w/2) * wideCost J A P w t z + z^w/2 * tail σ (t*w) z := by
  let v := fun k : ℕ => 𝔼 q : A, cost J A (P * (1+q.val)) (k*w)
  let u := fun k : ℕ => cost J A P (k*w)
  have h₀ : v 0 ≤ u 0 := by
    refine Finset.expect_le Finset.univ_nonempty fun q _ => ?_
    have h := qr_inf_eq_sub (hJ.wide_step (k:=0*w) hA hp (by omega) q.property)
    exact sub_nonneg.mp (h ▸ qr_nonneg _ _)
  have h₁ (k : ℕ) (hk : k < t) : v (k+1) ≤ u (k+1) - u k / 2 := by
    have hkw := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk)
    unfold v u
    rw [Nat.succ_mul] at hkw ⊢
    exact hJ.wide_drop hA hp (by omega)
  have h₂ : (z^w)^t * u t ≤ tail σ (t*w) z := by
    rw [← pow_mul, mul_comm w t]
    exact mul_le_mul_of_nonneg_left (qr_le_finrank _ _) (pow_nonneg hz _)
  have hm : (𝔼 q : A, wideCost J A (P*(1+q.val)) w t z) ≤
      (1-z^w/2) * wideCost J A P w t z + z^w/2 * tail σ (t*w) z := by
    have h := (telescope (pow_nonneg hz w) h₀ h₁).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ z^w/2)) _)
    unfold wideCost potential
    unfold potential v u at h
    rw [Finset.expect_sum_comm]
    simp_rw [← Finset.mul_expect]
    exact h
  obtain ⟨q,_,hq⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hm
  exact ⟨q,hq⟩

end Ramsey.Parity
