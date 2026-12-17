module
public import Ramsey.Encoding.Lift
public import Ramsey.Encoding.Event

@[expose] public section

/-! # Four lower bounds for arbitrary position-specific encodings -/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey
namespace Ramsey.Encoding

set_option synthInstance.maxSize 1024
variable {m : ℕ} {ε : ℝ}

theorem robust (hp : 0 < ε) (he : ε ≤ 1) (hlarge : 2^81/ε^2 ≤ (m:ℝ)) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬Robust ε G)) ≤ (1/2:ℝ)^m := by
  let δ := ε^2/256
  let b := ⌊ε*(m:ℝ)/8⌋₊
  obtain ⟨hm,hk,hs,hed⟩ := suffix_bounds hp he hlarge
  change 2^73*m ≤ b^2 at hk
  change 8*b ≤ m at hm
  change δ*(m:ℝ)^2 ≤ (b:ℝ)^2 at hs
  have hmpos : 0 < m := by
    have h : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hlarge
    exact_mod_cast h
  have hb : 512 ≤ b := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_left h.le 2
    omega
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by unfold δ; nlinarith
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_) (typical hb hm (by omega))
  rintro hbad ⟨e,htest⟩
  apply hbad
  intro H hGH L g hg
  have h := htest H (hGH.trans hed) L g hg
  refine ⟨?_,?_,?_,?_⟩
  · intro F _ D π
    have hd : threshold b ≤ D := le_of_not_gt fun h' => h.pc hb F D h' π
    have hr : (b : ℝ)^2 ≤ 512*(D:ℝ) := by
      exact_mod_cast (suffix_degree hb).trans (Nat.mul_le_mul_left _ hd)
    change δ/512*(m:ℝ)^2 ≤ (D:ℝ)
    linarith only [hs,hr]
  · intro n π
    obtain ⟨hw,hd,hz,hz',ht⟩ := Parity.edit_params hb hm (by omega)
    have ht' : 8*Parity.editZ m b*(3*(m:ℝ)^2+1) ≤ Parity.editT b := by
      simpa [Var,Positions,sq,mul_assoc] using ht
    have h₁ := h.affine hb hw hd hz hz' ht' π
    rw [Parity.edit_exp] at h₁
    exact (Real.exp_le_exp.mpr (affine_exponent hδ hmpos hb hs)).trans h₁
  · intro a ha ha' n π
    obtain ⟨D,_⟩ := π.dictionary
    obtain ⟨hw,hd,hj,hz,hz',ht,hc⟩ := wide_exponent hδ hδ' ha ha' hb hm hk hs
    exact (Real.exp_le_exp.mpr hc).trans (h.wide hb (by omega) ha hw hd hj hz hz' ht D)
  · intro F _ _ d n q w hd hw hc π
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hw' : 1 ≤ w := Nat.mul_pos (by omega : 0 < q-1) hd
    obtain ⟨hsc,he'⟩ := robust_scale hq hc hw' hw hb hm hδ hδ' hs
    exact (Real.exp_le_exp.mpr he').trans (h.field hb (by omega) rfl hsc π)

theorem joint (hp : 0 < ε) (he : ε ≤ 1) (hlarge : 2^81/ε^2 ≤ (m:ℝ)) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬(Unsat G ∧ Robust ε G))) ≤ 2*(1/2:ℝ)^m := by
  have hm : 2 ≤ m := by
    have hl : (2:ℝ) ≤ m := le_trans (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith) hlarge
    exact_mod_cast hl
  have h₁ := ramsey_first_cube (Vert m) hm (by simp [Vert])
  have h₂ := robust hp he hlarge
  rw [← expect_simple] at h₂ ⊢
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  by_cases hf : RamseyBad (Positions m) g
  · unfold flag
    split_ifs <;> norm_num
  have hu : Unsat (simple g) := unsat_of_not_bad (Equiv.refl _) g hf
  by_cases h : Robust ε (simple g) <;> simp [flag,hu,hf,h]

end Ramsey.Encoding
