module
public import Ramsey.CorePartition.Energy

/-! # Weighted weak regularity with a uniform bound on the number of cells -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition


variable {X C : Type} [Fintype X] {μ : X → ℝ} {A : X → X → ℝ} {ε : ℝ}

theorem square_test (hμ : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1) (he : 0 < ε)
    (w : X → X → ℝ) (hw : ∀ x y, |w x y| ≤ 1) (B : X → X → ℝ) :
    2 * ε * |rectangle μ (fun x y => w x y * B x y) univ univ| ≤
      rectangle μ (fun x y => B x y ^ 2) univ univ + ε^2 := by
  calc
    _ ≤ 2 * ε * rectangle μ (fun x y => |w x y * B x y|) univ univ :=
      mul_le_mul_of_nonneg_left (rect_abs hμ _ _ _) (by positivity)
    _ = rectangle μ (fun x y => 2 * ε * |w x y * B x y|) univ univ := by
      simp only [rectangle,mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ ≤ rectangle μ (fun x y => B x y ^ 2 + ε^2) univ univ := by
      refine rect_mono hμ (fun x y => ?_) _ _
      rw [abs_mul]
      have h : |w x y| * |B x y| ≤ |B x y| := mul_le_of_le_one_left (abs_nonneg _) (hw x y)
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * ε)).trans
      nlinarith only [sq_abs (B x y),sq_nonneg (|B x y| - ε)]
    _ = _ := by
      have h := rect_const μ (ε^2) univ univ
      rw [hm,one_mul,one_mul] at h
      conv_rhs => rw [← h]
      simp only [rectangle,mul_add,sum_add_distrib]

theorem improve [Fintype C] (hμ : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1)
    (ha : ∀ x y, 0 ≤ A x y) (hb : ∀ x y, A x y ≤ 1) (he : 0 < ε)
    {c : X → C} (hr : ¬ Regular μ A c ε) :
    ∃ S T : Finset X, energy μ A c + ε^2 < energy μ A (split c S T) := by
  unfold Regular CutBound at hr
  push Not at hr
  obtain ⟨w,hw,S,T,h⟩ := hr
  refine ⟨S,T,?_⟩
  rw [error_project hμ ha hb c S T w] at h
  have hg := square_test hμ hm he
    (fun x y => gate w (split c S T x) (split c S T y)) (fun _ _ => gate_bound hw _ _)
    (fun x y => step μ A (split c S T) x y - step μ A c x y)
  rw [energy_diff hμ ha hb c S T] at hg
  have hk := (mul_lt_mul_of_pos_left h (by positivity : 0 < 2 * ε)).trans_le hg
  linarith only [hk]

theorem refine_regular (hμ : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1)
    (ha : ∀ x y, 0 ≤ A x y) (hb : ∀ x y, A x y ≤ 1) (he : 0 < ε)
    (n : ℕ) [Fintype C] (c : X → C) (h : 1 ≤ energy μ A c + n * ε^2) :
    ∃ (D : Type) (_ : Fintype D) (d : X → D),
      Fintype.card D ≤ Fintype.card C * 4^n ∧ Regular μ A d ε := by
  induction n generalizing C with
  | zero =>
    refine ⟨C,inferInstance,c,by simp,?_⟩
    by_contra hn
    obtain ⟨S,T,hg⟩ := improve hμ hm ha hb he hn
    have hu := (energy_bounds hμ hm ha hb (split c S T)).2
    simp only [Nat.cast_zero,zero_mul,add_zero] at h
    linarith only [hu,hg,h,sq_nonneg ε]
  | succ n ih =>
    by_cases hr : Regular μ A c ε
    · exact ⟨C,inferInstance,c,Nat.le_mul_of_pos_right _ (by positivity),hr⟩
    obtain ⟨S,T,hg⟩ := improve hμ hm ha hb he hr
    have h' : 1 ≤ energy μ A (split c S T) + n * ε^2 := by
      rw [Nat.cast_succ] at h
      linarith only [h,hg]
    obtain ⟨D,hD,d,hd,hr'⟩ := ih (split c S T) h'
    refine ⟨D,hD,d,hd.trans (le_of_eq ?_),hr'⟩
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,pow_succ]
    ring

theorem regularity : RegularityGoal := by
  intro ε n he hn X hX μ A hμ hm ha hb
  let c : X → Unit := fun _ => ()
  have h : 1 ≤ energy μ A c + n * ε^2 :=
    hn.trans (le_add_of_nonneg_left (energy_bounds hμ hm ha hb c).1)
  obtain ⟨C,hC,d,hd,hr⟩ := refine_regular hμ hm ha hb he n c h
  exact ⟨C,hC,d,by simpa using hd,hr,density_bounds hμ ha hb d,
    project_total hμ ha hb d,fun hsymm => density_symm μ hsymm d⟩

end Ramsey.CorePartition
