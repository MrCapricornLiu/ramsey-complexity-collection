module
public import Ramsey.FieldLift

@[expose] public section

/-! # Explicit parameters for arbitrary finite fields -/

noncomputable section
namespace Ramsey.Blocks

variable {w m c q : ℕ}

def constant (q : ℕ) := 2^70*q^2
def exponent (m q w : ℕ) : ℝ :=
  (1/(64*(constant q:ℝ)))^w * (m:ℝ)^2 / (4*(constant q:ℝ)*w)

theorem rounding (hc : 1 ≤ c) (hm : 8*c ≤ m) (hw : 1 ≤ w) (hw' : w ≤ m) :
    let T := m^2 / (c*w) * w
    m^2 ≤ 2*(c*T) ∧ c*T ≤ m^2 ∧ 4*m ≤ T := by
  intro T
  have hsq : 8*(c*m) ≤ m^2 := by
    rw [← Nat.mul_assoc,sq]
    exact Nat.mul_le_mul_right _ hm
  have hl : m^2 < c*T + c*w := by
    unfold T
    rw [Nat.mul_left_comm]
    exact Nat.lt_div_mul_add (by positivity)
  have hu : c*T ≤ m^2 := by
    unfold T
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have := Nat.mul_le_mul_left c hw'
  refine ⟨by omega,hu,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [Nat.mul_left_comm]
  omega

theorem explicit_scale (hq : 2 ≤ q) (hm : 8 * constant q ≤ m)
    (hw : 1 ≤ w) (hw' : w ≤ m) :
    let t := m^2/(constant q*w)
    let z := 1/(64*(constant q:ℝ))
    Scale m (m/8) q w t z ∧ exponent m q w ≤ z^w*t/2 := by
  intro t z
  let c := constant q
  change 8*c ≤ m at hm
  have hq' : 1 ≤ q^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc : 2^70 ≤ c := Nat.le_mul_of_pos_right _ hq'
  have hc' : 1 ≤ c := by omega
  obtain ⟨hlo,hhi,hh⟩ : m^2 ≤ 2*(c*(t*w)) ∧ c*(t*w) ≤ m^2 ∧ 4*m ≤ t*w :=
    rounding hc' hm hw hw'
  have hr : (m:ℝ)^2 ≤ 2*((c:ℝ)*(↑t*w)) := by exact_mod_cast hlo
  have hz : 0 < (c:ℝ) := by positivity
  have hz' : 0 < z := by change 0 < 1/(64*(c:ℝ)); positivity
  refine ⟨⟨hw,?_,?_,?_,hz',?_,?_⟩,?_⟩
  · exact (show 2*(m/8) ≤ t*w by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hx : m ≤ 128 * (m / 8 / 8) := by omega
    have hy : m ≤ 256 * (m / 8 / 32 + 1) := by omega
    have ht : m^2 ≤ 32768 * threshold (m / 8) := by
      unfold threshold
      nlinarith only [Nat.mul_le_mul hx hy]
    have h₁ : 2^70*(q*(q*(t*w))) ≤ m^2 := by
      simpa only [c,constant,sq,Nat.mul_assoc] using hhi
    have h₂ : 1 ≤ m^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (by omega))
    omega
  · have h₁ := (Nat.mul_le_mul_right (t*w) hc).trans hhi
    have hb : m ≤ 16 * (m / 8) := by omega
    nlinarith only [h₁, Nat.mul_le_mul_left m hb, Nat.zero_le (t*w)]
  · change 1/(64*(c:ℝ)) ≤ 1/4
    have h : (1:ℝ) ≤ c := by exact_mod_cast hc'
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have hb : 3*(m:ℝ)*(↑(m/8 : ℕ)) ≤ 3*(m:ℝ)^2 := by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_self m 8) (by positivity)
    change 8*(1/(64*(c:ℝ)))*(3*(m:ℝ)*↑(m/8 : ℕ)) ≤ ↑(t*w)
    rw [Nat.cast_mul]
    field_simp
    nlinarith only [hb,hr,sq_nonneg (m:ℝ)]
  · change z^w*(m:ℝ)^2/(4*(c:ℝ)*w) ≤ _
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring)

end Ramsey.Blocks

namespace Ramsey

variable {m a : ℕ}
open Blocks

/-- Simultaneous lower bound for every finite field, degree and proof.
An ordinary clique proof needs no selector. -/
def FieldBounds (G : SimpleGraph (Vert m)) : Prop :=
  ∀ g : RG m, simple g = G → ∀ (F : Type) [Field F] [Fintype F] (d n : ℕ),
    let q := Fintype.card F
    let w := (q-1)*d
    1 ≤ d → w ≤ m → 8*Blocks.constant q ≤ m →
      (Nonempty (ResPC (ramseyInputs (Positions m) F g) d n) ∨
       Nonempty (ResPC (cliqueInputs (Positions m) F g) d n)) →
        Real.exp (Blocks.exponent m q w) ≤ 4*(n:ℝ)

theorem HasTests.fields {e : Fin a ⊕ Fin (m/8) ≃ Fin m} {G : SimpleGraph (Vert m)}
    (h : HasTests e G) (hb : 512 ≤ m/8) (hk : 3*m ≤ (m/8)^2) :
    FieldBounds G := by
  intro g hg F _ _ d n q w hd hw hm π
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hw' : 1 ≤ w := Nat.mul_pos (by omega : 0 < q - 1) hd
  obtain ⟨hs,he⟩ := Blocks.explicit_scale hq hm hw' hw
  exact (Real.exp_le_exp.mpr he).trans ((h g hg).field_size hb hk rfl hs π)

end Ramsey
