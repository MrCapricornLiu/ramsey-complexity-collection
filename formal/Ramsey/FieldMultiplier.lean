module
public import Ramsey.FieldRank

@[expose] public section

/-! # A common multiplier over finite fields

Sampling a degree-w equation costs (q-1)w in the approximant, but
releases a subspace after shifting the multiplier degree by only w.
-/
noncomputable section
open scoped BigOperators Classical
open Module
namespace Ramsey.Blocks
open Parity (potential telescope pot_mono)

variable {ι β F : Type} [Field F] [Fintype ι] [Fintype β]
variable {A I : Space ι β F} {w t k s : ℕ} {z : ℝ}

def mass (ι β F : Type) [Field F] [Fintype ι] [Fintype β] (w t : ℕ) (z : ℝ) : ℝ :=
  potential t (z^w) (fun j => finrank F (layer ι β F (j*w)))

def tail (ι β F : Type) [Field F] [Fintype ι] [Fintype β] (T : ℕ) (z : ℝ) : ℝ :=
  z^T * (finrank F (layer ι β F T) : ℝ)

def risk (A : Space ι β F) (P : Cube ι β → F) (w t : ℕ) (z : ℝ) : ℝ :=
  potential t (z^w) (fun k => cost A P (k*w))

theorem mass_one (ι β F : Type) [Field F] [Fintype ι] [Fintype β]
    (hz : 0 ≤ z) (w t : ℕ) : 1 ≤ mass ι β F w t z := by
  have h₀ : 1 ≤ finrank F (layer ι β F (0*w)) := by
    rw [layer_dim]
    exact Finset.card_pos.mpr ⟨∅,by simp [Parity.smallSupports]⟩
  calc
    _ ≤ (z^w)^0 * (finrank F (layer ι β F (0*w)) : ℝ) := by rw [pow_zero,one_mul]; exact_mod_cast h₀
    _ ≤ mass ι β F w t z := Finset.single_le_sum
      (f := fun k => (z^w)^k * (finrank F (layer ι β F (k*w)) : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos t))

/-- Reuse the binary binomial estimate. The dimension is field independent
because the squarefree monomials are independent in every characteristic. -/
theorem tail_bound (ι β F : Type) [Field F] [Fintype ι] [Fintype β]
    {T : ℕ} (hz : 0 < z) (hz' : z ≤ 1/4) (ht : 8*z*(Fintype.card (ι × β) : ℝ) ≤ T) :
    tail ι β F T z ≤ Real.exp (-(T:ℝ)/4) := by
  let u : Parity.Func (ι × β) →ₗ[Parity.K] (Cube ι β → Parity.K) :=
    ⟨⟨fun f a => f (Function.uncurry a),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have h : arraySpan Parity.K (Parity.smallSupports ι β T) ≤
      (Parity.V (ι × β) T).map u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact ⟨_,Parity.bitMon_V (Finset.mem_filter.mp s.property).2,rfl⟩
  apply le_trans _ (Parity.layer_tail (ι × β) hz hz' ht)
  unfold tail
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [layer_dim,← array_dim Parity.K]
  exact Nat.cast_le.mpr ((Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _))

variable [Fintype F]

theorem next_factor (hA : A ≤ layer ι β F w) (P : Cube ι β → F) (hz : 0 ≤ z) (t : ℕ) :
    ∃ q : A, risk A (P * test q.val) w t z ≤
      (1-z^w/2)*risk A P w t z + z^w/2 * tail ι β F (t*w) z := by
  let v := fun k : ℕ => 𝔼 q : A, cost A (P * test q.val) (k*w)
  let u := fun k : ℕ => cost A P (k*w)
  have h₀ : v 0 ≤ u 0 := Finset.expect_le Finset.univ_nonempty
    (fun q _ => qr_antitone _ (errors_step A P _))
  have h₁ : ∀ k < t, v (k+1) ≤ u (k+1) - u k / 2 := by
    intro k _
    unfold v u
    rw [Nat.succ_mul]
    exact mean_drop hA P (k*w)
  have h₂ : (z^w)^t * u t ≤ tail ι β F (t*w) z := by
    rw [← pow_mul,mul_comm w t]
    exact mul_le_mul_of_nonneg_left (qr_le_finrank _ _) (pow_nonneg hz _)
  have h₃ : (𝔼 q : A, risk A (P * test q.val) w t z) ≤
      (1-z^w/2)*risk A P w t z + z^w/2 * tail ι β F (t*w) z := by
    have h := (telescope (pow_nonneg hz w) h₀ h₁).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ z^w/2)) _)
    unfold risk potential
    unfold potential v u at h
    rw [Finset.expect_sum_comm]
    simp_rw [← Finset.mul_expect]
    exact h
  obtain ⟨q, _, hq⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h₃
  exact ⟨q,hq⟩

def Approx (A : Space ι β F) (w t : ℕ) (P : Cube ι β → F) : Prop :=
  P ∈ layer ι β F ((Fintype.card F - 1)*(t*w)) ∧ ∀ x, (∀ g ∈ A, g x = 0) → P x = 1

theorem iterate (hA : A ≤ layer ι β F w)
    (hz : 0 ≤ z) (hz' : z^w ≤ 1/4) (a t : ℕ) :
    ∃ P : Cube ι β → F, Approx A w a P ∧ risk A P w t z ≤
      (1-z^w/2)^a * mass ι β F w t z + tail ι β F (t*w) z := by
  induction a with
  | zero =>
    refine ⟨1,⟨one_layer,fun _ _ => rfl⟩,?_⟩
    rw [pow_zero,one_mul]
    have : 0 ≤ tail ι β F (t*w) z := by unfold tail; positivity
    exact (pot_mono (pow_nonneg hz w) fun _ _ => qr_le_finrank _ _).trans
      (le_add_of_nonneg_right this)
  | succ a ih =>
    obtain ⟨P,hp,hb⟩ := ih
    obtain ⟨q,hq⟩ := next_factor hA P hz t
    refine ⟨P * test q.val,⟨?_,?_⟩,?_⟩
    · rw [Nat.succ_mul,Nat.mul_add]
      exact mul_layer hp.1 (Submodule.sub_mem _ one_layer (pow_layer (hA q.property) _))
    · intro x hx
      rw [Pi.mul_apply,hp.2 x hx,test_zero _ _ (hx _ q.property),mul_one]
    · rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-z^w/2)]

theorem small_risk (hA : A ≤ layer ι β F w) (hw : 1 ≤ w) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (ι × β) : ℝ) ≤ ↑(t*w)) :
    ∃ P : Cube ι β → F, Approx A w t P ∧ risk A P w t z ≤
      2*Real.exp (-(z^w*t)/2) * mass ι β F w t z := by
  have hzw : z^w ≤ 1/4 :=
    (pow_le_of_le_one hz.le (by linarith) (show w ≠ 0 by omega)).trans hz'
  obtain ⟨P,hp,h⟩ := iterate hA hz.le hzw t t
  have hm := mass_one ι β F hz.le w t
  have hx : (1-z^w/2)^t ≤ Real.exp (-(z^w*t)/2) := by
    rw [show -(z^w * (t:ℝ)) / 2 = t * (-(z^w/2)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(z^w/2))]) _
  have hy : tail ι β F (t*w) z ≤ Real.exp (-(z^w*t)/2) := by
    apply (tail_bound ι β F hz hz' ht).trans
    apply Real.exp_le_exp.mpr
    have htw : (t:ℝ) ≤ ↑(t*w) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right t hw)
    nlinarith [show (0:ℝ) ≤ t by positivity]
  refine ⟨P,hp,h.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ mass ι β F w t z by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(z^w*t)/2)).le
  linarith

theorem common (A : Fin s → Space ι β F)
    (hA : ∀ i, A i ≤ layer ι β F w) (hw : 1 ≤ w) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (ι × β) : ℝ) ≤ ↑(t*w))
    (hl : ∀ j ≤ t*w, (finrank F (layer ι β F j) : ℝ) / 2 ≤ qr (layer ι β F j) I)
    (hs : 4 * (s:ℝ) < Real.exp (z^w*t/2)) :
    ∃ P : Fin s → Cube ι β → F, (∀ i, Approx (A i) w t (P i)) ∧
      ∃ f ∈ layer ι β F (t*w), f ∉ I ∧ ∀ i, f ∈ errors (A i) (P i) := by
  choose P hp hc using fun i => small_risk (hA i) hw hz hz' ht
  refine ⟨P,hp,?_⟩
  by_contra hn
  have hh : ∀ k ≤ t, layer ι β F (k*w) ⊓ (⨅ i, errors (A i) (P i)) ≤ I := by
    intro k hk f hf
    exact by_contra fun hfi =>
      hn ⟨f,layer_mono (Nat.mul_le_mul_right w hk) hf.1,hfi,(Submodule.mem_iInf _).mp hf.2⟩
  have hm : mass ι β F w t z / 2 ≤ ∑ i, risk (A i) (P i) w t z := by
    unfold mass risk potential
    rw [Finset.sum_div,Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_le_sum
    intro k hk
    rw [mul_div_assoc,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    apply (hl _ (Nat.mul_le_mul_right w hk')).trans
    apply qr_le_sum Finset.univ (fun i => errors (A i) (P i))
    simpa using hh k hk'
  have htotal := hm.trans (Finset.sum_le_sum fun i _ => hc i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
  have hpos := lt_of_lt_of_le zero_lt_one (mass_one ι β F hz.le w t)
  have hs' : 4 * (s:ℝ) * Real.exp (-(z^w*t)/2) < 1 := by
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hs
  linarith [mul_lt_mul_of_pos_right hs' hpos]

end Ramsey.Blocks
