module
public import Ramsey.Scale.Joint
public import Ramsey.Scale.Upper

/-! # The common prefix and all main finite proof bounds in one event -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Ramsey Ramsey.Simultaneous
namespace BinaryRamsey

set_option synthInstance.maxSize 1024

open Ramsey.Parity (rb batches robust_params full_capacity full_union)

theorem scale_half (b : ℕ) (hb : 512 ≤ b) : Real.exp (-Scale.exponent b) ≤ 1/2 := by
  have hc : 16*(b+1) ≤ Scale.scale b :=
    (Scale.padding hb).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 1 ≤ Scale.exponent b := by
    unfold Scale.exponent
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hc
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith) (Real.add_one_le_exp _))

theorem common_error {m : ℕ} (hm : 2^23 ≤ m)
    (e : Fin (m - rb m) ⊕ Fin (rb m) ≃ Fin m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (∃ u, ¬Common e (reindex u G))) ≤ (1/2:ℝ)^m := by
  obtain ⟨hb,hk,_⟩ := robust_params hm
  have hc : 3*m*(3*m*batches m) ≤ 2^(m-rb m) := by
    refine le_trans ?_ (full_capacity hm)
    gcongr
    omega
  refine (Scale.prefix_solution _ _ _ _ e hb hk hc _ reindex).trans ?_
  simp only [Fintype.card_perm, Vert, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  apply le_trans _ (full_union hm)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (scale_half _ hb) _)
  exact le_mul_of_one_le_left (by positivity) (by simp)

theorem common_to_tests {m a b : ℕ} {e : Fin a ⊕ Fin b ≃ Fin m}
    {G : SimpleGraph (Vertex m)} (h : Common e G) : HasTests e G := by
  obtain ⟨p,hp,hq⟩ := h
  exact fun g hg F _ => ⟨p,hp,hq g hg F⟩

theorem joint_prefix : JointPrefixGoal := by
  intro m hm e
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  have h₂ := common_error hm e
  rw [← expect_simple] at h₂ ⊢
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  by_cases hn : RamseyBad (Fin (3*m)) g
  · simp only [flag,hn,↓reduceIte]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad _ _) = 0 from ite_eq_right hn,zero_add]
  apply flag_mono
  intro h
  by_contra ht
  apply h
  intro u
  have hc : Common e (reindex u (simple g)) := by_contra fun hh => ht ⟨u,hh⟩
  have hu := unsat_of_not_bad u g hn
  refine ⟨hc,combined_of_test (e:=e) hm (common_to_tests hc) hu (no_both g u hn).1,?_⟩
  intro f hf F _ d hd
  exact Unsat.equations_complete F f (hf.symm ▸ hu) hd

end BinaryRamsey
