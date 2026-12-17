module
public import Ramsey.Unary.Deleted
public import Ramsey.Unary.Collision

/-! # Simultaneous failure under edge deletions -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Unary.Pairs

variable {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
variable {h k q : ℕ} {ε s r : ℝ}

def weight (n : ℕ) (ε : ℝ) := (n:ℝ)^(2-ε)

omit [LinearOrder V] in
def immune (ε : ℝ) (k q : ℕ) (s : ℝ) (R : V → V → Prop) :=
  ∀ H, Loss ε R H → Hard H (fun (_ : Fin k) _ => True) q s

private lemma price_bound (hq : 2 ≤ q) (hh : 2*q-1 ≤ h) (hs : 0 < s)
    (g : Draw V) (μ : ℝ) :
    flag (¬ immune ε k q s (graph g)) * μ^2 ≤
      2 * (Z h g - μ)^2 + 4 * weight (Fintype.card V) ε * D h 2 g + (4*s) * D h q g := by
  have h0 : 0 ≤ (4*s) * D h q g := mul_nonneg (by positivity) (D_nn ..)
  have h1 : 0 ≤ 4 * weight (Fintype.card V) ε * D h 2 g :=
    mul_nonneg (by unfold weight; positivity) (D_nn ..)
  unfold flag
  split
  · rename_i hbad
    unfold immune at hbad
    push Not at hbad
    obtain ⟨H,hl,hb⟩ := hbad
    have he : (Z h g)^2 ≤ 2 * weight (Fintype.card V) ε * D h 2 g +
        2 * s * D h q g := deleted_bound hl hq hh hb
    nlinarith [sq_nonneg (2*Z h g - μ)]
  · rw [zero_mul]
    exact add_nonneg (add_nonneg (by positivity) h1) h0

lemma rare_immune {u v : ℝ} (hn : h ≤ Fintype.card V)
    (hq : 2 ≤ q) (hh : 2*q-1 ≤ h) (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h2 : ∀ t, 2 ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ u)
    (hb : ∀ t, q ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ v) :
    probability (V := V) (1/2) (fun R => ¬ immune ε k q s R)
      ≤ (h+1:ℝ) * (2*u + 4*weight (Fintype.card V) ε*u + 4*s*v) := by
  let μ := mean (Fintype.card V) h
  have hp : 0 < μ := mul_pos (by exact_mod_cast Nat.choose_pos hn) (by unfold base; positivity)
  rw [← half_rate,probability_rate]
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [expect_mul]
  refine le_trans (expect_le_expect (fun g _ =>
    price_bound (k := k) (ε := ε) hq hh hs g μ)) ?_
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,← mul_expect]
  have ht := D_bound 2 hu h2
  apply le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((variance h).trans ht) (by norm_num))
    (mul_le_mul_of_nonneg_left ht (by unfold weight; positivity)))
    (mul_le_mul_of_nonneg_left (D_bound q hv hb) (by positivity)))
  unfold μ
  exact le_of_eq (by ring)

theorem robust_failure {u v : ℝ} (hn : h ≤ Fintype.card V)
    (hq : 2 ≤ q) (hh : 2*q-1 ≤ h) (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h2 : ∀ t, 2 ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ u)
    (hb : ∀ t, q ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ v) :
    probability (V := V) (1/2) (fun R => ¬ Robust ε k q s R) ≤
      (Fintype.card V:ℝ)^k * (1/2)^(k.choose 2) +
      (h+1:ℝ) * (2*u + 4*weight (Fintype.card V) ε*u + 4*s*v) := by
  refine le_trans (split_probability (by norm_num) (by norm_num) ?_)
    (add_le_add (clique_probability (by norm_num) (by norm_num) k)
      (rare_immune (k := k) hn hq hh hs hu hv h2 hb))
  intro R _ _ hn'
  by_cases hc : hasClique R k
  · exact .inl hc
  right
  intro low
  refine hn' ⟨hc,fun H hl => ⟨line_bound_of_charged H hs ?_,?_⟩⟩
  · intro F _ n π
    exact low H hl F _ (π.proves _ hq (by simp))
  · intro F _ C hm
    exact low H hl F C (count_to_positions hl.2.1 hm)

end Ramsey.Unary.Pairs
