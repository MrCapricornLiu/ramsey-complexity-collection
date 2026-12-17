module
public import Ramsey.WitnessMap
public import Ramsey.FieldNumbers
public import Ramsey.Completeness

@[expose] public section

/-! # Finite statement with explicit constants and all quantifiers -/

noncomputable section
open scoped BigOperators Classical
open Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024

variable {m : ℕ}

open Ramsey.Parity (rb batches rz rt robust_params robust_size full_capacity full_union)

theorem exp_half (b : ℕ) : Real.exp (-(2:ℝ)^(b/8)) ≤ 1/2 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b/8)])
      (Real.add_one_le_exp _))

theorem simultaneous_fields_failure (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (∃ u : Equiv.Perm (Vertex m),
      ¬(AllBounds (rb m) (rt m) rz (reindex u G) ∧
        WideAll (rb m) (reindex u G) ∧ FieldBounds (reindex u G)))) ≤ (1/2:ℝ)^m := by
  obtain ⟨hb,hk,_,hw,hd,ht⟩ := robust_params hm
  let e : Fin (m-rb m) ⊕ Fin (rb m) ≃ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, rb]
    omega)
  have h := family_tests reindex e hb hk (full_capacity hm)
  refine le_trans ?_ (h.trans ?_)
  · refine Finset.expect_le_expect fun G _ => flag_mono ?_
    rintro ⟨u,hu⟩
    exact ⟨u, fun hj => hu ⟨hj.bounds hb hw hd (by unfold rz; positivity)
      (by unfold rz; norm_num) ht, hj.wide hb hk, hj.fields hb hk⟩⟩
  simp only [Fintype.card_perm, Vert, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  apply le_trans _ (full_union hm)
  change _ ≤ _ * ((1 + (exCount m (rb m) : ℝ)) * _)
  gcongr
  exact exp_half _

theorem simultaneous_failure (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (∃ u : Equiv.Perm (Vertex m),
      ¬AllBounds (rb m) (rt m) rz (reindex u G))) ≤ (1/2:ℝ)^m := by
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_) (simultaneous_fields_failure hm)
  exact fun ⟨u,h⟩ => ⟨u,fun hu => h hu.1⟩

/-- Hardness, existence of an explicit-size refutation, and simultaneous
lower bounds for every field and all binary semantic affine DAGs. -/
def CompleteBounds (G : SimpleGraph (Vertex m)) : Prop :=
  Hard (1/2^45) G ∧
  (∃ n, n + 1 = 3*2^(3*m*m+1) ∧ Nonempty (Refutation G n)) ∧
  ∀ g : RG m, simple g = G →
    (∀ (F : Type) [Field F], ∀ D < threshold (m/8), ¬ PC (ramseyInputs (Positions m) F g) D 1) ∧
    (∀ n, Parity.Refutation (Parity.leaf (Positions m) g) n → Real.exp ((m:ℝ)^2 / 2^45) ≤ n)

/-- The same typical graph works for all labelings and all fields. -/
theorem simultaneous_fields (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬ ∀ u : Equiv.Perm (Vertex m),
      CompleteBounds (reindex u G) ∧
      WideAll (rb m) (reindex u G) ∧ FieldBounds (reindex u G))) ≤ 2*(1/2:ℝ)^m := by
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  have h₂ := simultaneous_fields_failure hm
  rw [← expect_simple] at h₂ ⊢
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  by_cases hbad : RamseyBad (Fin (3*m)) g
  · simp only [flag, hbad, ↓reduceIte]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad (Fin (3*m)) g) = 0 from ite_eq_right hbad, zero_add]
  apply flag_mono
  intro h
  by_contra hn
  apply h
  intro u
  obtain ⟨hu,hwide⟩ : AllBounds (rb m) (rt m) rz (reindex u (simple g)) ∧
      WideAll (rb m) (reindex u (simple g)) ∧ FieldBounds (reindex u (simple g)) :=
    by_contra fun hu => hn ⟨u,hu⟩
  refine ⟨?_,hwide⟩
  have unsat := unsat_of_not_bad u g hbad
  refine ⟨⟨unsat,?_⟩,unsat.exists_refutation_size,?_⟩
  · rw [reindex_simple] at hu ⊢
    intro n π
    apply le_trans _ (robust_size hm ((allBounds_simple _ |>.mp hu).2 n (affineProof _ π)))
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have he : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (m:ℝ))]
  · intro g' he
    exact ⟨(hu g' he).1,fun n π => robust_size hm ((hu g' he).2 n π)⟩

theorem simultaneous_wide (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬ ∀ u : Equiv.Perm (Vertex m),
      CompleteBounds (reindex u G) ∧ WideAll (rb m) (reindex u G))) ≤ 2*(1/2:ℝ)^m := by
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_) (simultaneous_fields hm)
  exact fun h hg => h (fun u => ⟨(hg u).1,(hg u).2.1⟩)

theorem simultaneous (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬ ∀ u : Equiv.Perm (Vertex m),
      CompleteBounds (reindex u G))) ≤ 2*(1/2:ℝ)^m := by
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_) (simultaneous_wide hm)
  exact fun h hg => h (fun u => (hg u).1)

end BinaryRamsey
