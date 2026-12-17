module
public import Ramsey.Sparse.Syntax
public import Ramsey.Sparse.Lift
public import Ramsey.BranchSyntax

@[expose] public section

/-! # All fields and all labelings on the same graph

Only the distinct signed supports in lines used as operands of a variable
multiplication are counted. An occurrence upper bounds this charge, and
the multiplier variable itself is not charged.
-/

noncomputable section
open MvPolynomial
open scoped BigOperators Classical
open Ramsey
namespace Ramsey.Sparse

set_option synthInstance.maxSize 1024
variable {σ F : Type} [Field F] {m a : ℕ}

def Hard (m : ℕ) (A : Set (MvPolynomial σ F)) : Prop :=
  (∀ Γ, Derives A Γ 1 → Real.exp ((m:ℝ)^2 / 2^43) ≤ Γ.card) ∧
  ∀ n, ∀ π : PCR A n, Real.exp ((m:ℝ)^2 / 2^43) ≤ π.used.card ∧
    Real.exp ((m:ℝ)^2 / 2^43) ≤ π.monomials.card ∧ Real.exp ((m:ℝ)^2 / 2^43) ≤ π.size

private theorem of_derives {A : Set (MvPolynomial σ F)}
    (h : ∀ Γ, Derives A Γ 1 → Real.exp ((m:ℝ)^2 / 2^43) ≤ Γ.card) : Hard m A := by
  refine ⟨h,fun n π => ?_⟩
  have h' := h π.used π.derives
  exact ⟨h',h'.trans (by exact_mod_cast (π.card_used_le.trans π.card_terms_le)),
    h'.trans (by exact_mod_cast π.card_used_le_size)⟩

open Ramsey.Parity (rb rt rz robust_params)

theorem from_test (hm : 2^23 ≤ m)
    {e : Fin a ⊕ Fin (rb m) ≃ Fin m} {g : RG m} (h : Witnesses e g) :
    Hard m (ramseyInputs (Positions m) F g) ∧ Hard m (cliqueInputs (Positions m) F g) := by
  obtain ⟨hb,_,_,hw,hd,ht⟩ := robust_params hm
  obtain ⟨p,hp,hg⟩ := h F
  have hw' : 1 ≤ rt m := by omega
  have hd' : 3 * rt m < threshold (rb m) := by omega
  have h₁ : 0 < rz := by unfold rz; norm_num
  have h₂ : rz ≤ 1 := by unfold rz; norm_num
  have ha : Real.exp ((m:ℝ)^2 / 2^43) ≤ Real.exp (rz * rt m) := by
    apply Real.exp_le_exp.mpr
    have h₃ : 2^19 ≤ m^2 := by nlinarith
    have h₄ : m^2 ≤ 2^19 * rt m := by unfold rt; omega
    have h₅ : (m:ℝ)^2 ≤ 2^19 * (rt m:ℝ) := by exact_mod_cast h₄
    unfold rz
    linarith
  simp only [Var, Fintype.card_option] at ht
  constructor
  · refine of_derives (fun Γ π => ha.trans (restricted hb hg (pin_leaf e p)
      (pin_input e p hp g) (fun q hq => (input_degrees g q hq).trans hw) hw' hd' h₁ h₂ ?_ π))
    simp only [Var, Fintype.card_option]
    linarith [mul_nonneg h₁.le (Nat.cast_nonneg (Fintype.card (Positions m × Fin m)) : (0:ℝ) ≤ _)]
  · refine of_derives (fun Γ π => ha.trans (restricted hb hg (fun v => pin_leaf e p (some v))
      (pin_clique_input e p hp g) (fun q hq => (clique_degrees g q hq).trans (by omega))
      hw' hd' h₁ h₂ ?_ π))
    push_cast at ht
    linarith [mul_nonneg h₁.le (Nat.cast_nonneg (Fintype.card (Positions m × Fin m)) : (0:ℝ) ≤ _)]

def Bounds (G : SimpleGraph (Vert m)) : Prop :=
  ∀ g : RG m, simple g = G → ∀ (F : Type) [Field F],
    Hard m (ramseyInputs (Positions m) F g) ∧ Hard m (cliqueInputs (Positions m) F g)

theorem of_tests (hm : 2^23 ≤ m) {e : Fin a ⊕ Fin (rb m) ≃ Fin m}
    {G : SimpleGraph (Vert m)} (h : HasTests e G) : Bounds G :=
  fun g he _F _ => from_test hm (h g he)

end Ramsey.Sparse

namespace BinaryRamsey

set_option synthInstance.maxSize 1024
variable {m : ℕ}
open Ramsey.Parity (rb rt rz robust_params robust_size full_capacity full_union)

def Combined (G : SimpleGraph (Vertex m)) : Prop :=
  Article G ∧ Branch.Bounds G ∧ Sparse.Bounds G

theorem combined_of_test (hm : 2^23 ≤ m)
    {e : Fin (m - rb m) ⊕ Fin (rb m) ≃ Fin m} {G : SimpleGraph (Vertex m)}
    (h : HasTests e G) (hu : Unsat G) (hn : NoClique G) : Combined G := by
  obtain ⟨hb,hk,_,hw,hd,ht⟩ := robust_params hm
  refine ⟨article_of_bounds ?_ (h.wide hb hk) (h.fields hb hk),
    (branch_of_test hm hn h).syntax,Sparse.of_tests hm h⟩
  have ha := h.bounds hb hw hd (by unfold rz; positivity) (by unfold rz; norm_num) ht
  refine ⟨⟨hu,?_⟩,hu.exists_refutation_size,fun g he => ⟨(ha g he).1,
    fun n π => robust_size hm ((ha g he).2 n π)⟩⟩
  obtain ⟨g,rfl⟩ := representative G
  intro n π
  apply le_trans _ (robust_size hm ((ha g rfl).2 n (affineProof g π)))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg (m:ℝ))]

private theorem test_error (hm : 2^23 ≤ m) (e : Fin (m - rb m) ⊕ Fin (rb m) ≃ Fin m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (∃ u, ¬HasTests e (reindex u G))) ≤ (1/2:ℝ)^m := by
  obtain ⟨hb,hk,_⟩ := robust_params hm
  refine (family_tests reindex e hb hk (full_capacity hm)).trans ?_
  simp only [Fintype.card_perm, Vert, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  apply le_trans _ (full_union hm)
  change _ ≤ _ * ((1 + (exCount m (rb m) : ℝ)) * _)
  gcongr
  exact exp_half _

private def split (m : ℕ) : Fin (m - rb m) ⊕ Fin (rb m) ≃ Fin m :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,rb]
    omega)

/-- The sparse bound and the earlier bounds, with no extra exceptional graphs. -/
theorem combined (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬∀ u : Equiv.Perm (Vertex m),
      Combined (reindex u G))) ≤ 2*(1/2:ℝ)^m := by
  let e := split m
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  have h₂ := test_error hm e
  rw [← expect_simple] at h₂ ⊢
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  have good (hn : ¬RamseyBad (Fin (3*m)) g) (h : ¬∃ u, ¬HasTests e (reindex u (simple g))) :
      ∀ u, Combined (reindex u (simple g)) :=
    fun u => combined_of_test (e:=e) hm (by_contra fun hx => h ⟨u,hx⟩)
      (unsat_of_not_bad u g hn) (no_both g u hn).1
  simp only [flag]
  split_ifs <;> norm_num1
  exact False.elim (by solve_by_elim)

/-- In addition, require a passing test on the complement for each labeling. -/
theorem combined_both (hm : 2^23 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬∀ u : Equiv.Perm (Vertex m),
      Combined (reindex u G) ∧ Branch.Bounds (reindex u Gᶜ) ∧ Sparse.Bounds (reindex u Gᶜ))) ≤
        3*(1/2:ℝ)^m := by
  let e := split m
  let fail := fun G : SimpleGraph (Vertex m) => ∃ u, ¬HasTests e (reindex u G)
  have h₂ : (𝔼 G, flag (fail G)) ≤ (1/2:ℝ)^m := test_error hm e
  let p := Function.Involutive.toPerm (fun G : SimpleGraph (Vertex m) => Gᶜ) compl_compl
  have h₃ : (𝔼 G, flag (fail Gᶜ)) ≤ (1/2:ℝ)^m :=
    le_trans (Fintype.expect_equiv p _ (fun G => flag (fail G)) (fun _ => rfl)).le h₂
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  rw [← expect_simple] at h₂ h₃ ⊢
  rw [show 3*(1/2:ℝ)^m = (1/2:ℝ)^m + (1/2:ℝ)^m + (1/2:ℝ)^m by ring]
  apply le_trans _ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  have good (hn : ¬RamseyBad (Fin (3*m)) g) (h : ¬fail (simple g)) (hc : ¬fail (simple g)ᶜ) :
      ∀ u, Combined (reindex u (simple g)) ∧ Branch.Bounds (reindex u (simple g)ᶜ) ∧
        Sparse.Bounds (reindex u (simple g)ᶜ) := by
    intro u
    obtain ⟨hL,hR⟩ := no_both g u hn
    have he : HasTests e (reindex u (simple g)ᶜ) := by_contra fun hx => hc ⟨u,hx⟩
    exact ⟨combined_of_test (e:=e) hm (by_contra fun hx => h ⟨u,hx⟩)
        (unsat_of_not_bad u g hn) hL,
      (branch_of_test hm hR he).syntax,Sparse.of_tests hm he⟩
  simp only [flag]
  split_ifs <;> norm_num1
  exact False.elim (by solve_by_elim)

end BinaryRamsey
