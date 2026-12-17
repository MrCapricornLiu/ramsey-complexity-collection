module
public import Ramsey.Unary.Moments
public import Ramsey.Unary.Hits
public import Ramsey.Unary.Fixed

/-! # From second moments to a finite lower bound -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Unary.Pairs

variable {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
variable {h k q : ℕ} {r s : ℝ}

private lemma meet_aux {A : Finset V} {t : ℕ} (ha : A.card = h) (ht : t ≤ h) :
    ((((powersetCard h (univ : Finset V)).filter fun B => (A ∩ B).card = t).card):ℝ) ≤
      ((Fintype.card V).choose h:ℝ) * ((h:ℝ)^2 / Fintype.card V)^t := by
  refine le_trans ?_ (meet_ratio ha ht)
  apply le_of_eq
  congr 4
  funext B
  congr 4
  exact Subsingleton.elim _ _

lemma D_bound (q : ℕ) (hr : 0 ≤ r)
    (hb : ∀ t, q ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ r) :
    (𝔼 g : Draw V, D h q g) ≤ (mean (Fintype.card V) h)^2 * (h+1:ℝ) * r := by
  rw [D_weighted,weighted_mean]
  let L := powersetCard h (univ : Finset V)
  let u := ((Fintype.card V).choose h:ℝ)
  let F (t : ℕ) := (base h)^2 * (2:ℝ)^(t.choose 2) * flag (q ≤ t)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hl (A) (ha : A ∈ L) :
      ∑ B ∈ L, F (A ∩ B).card ≤ ∑ _ ∈ range (h+1), u * (base h)^2 * r := by
    have haa := (mem_powersetCard.mp ha).2
    have hmap (B) (_ : B ∈ L) : (A ∩ B).card ∈ range (h+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_left |>.trans haa.le))
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_le_sum fun t ht => ?_
    have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
    rw [sum_congr rfl (g := fun _ => F t) fun B hB => congrArg F (mem_filter.mp hB).2,
      sum_const,nsmul_eq_mul]
    by_cases hh : q ≤ t
    · simp only [F,flag,hh,ite_true,mul_one]
      refine (mul_le_mul_of_nonneg_right (meet_aux haa ht') (by positivity)).trans ?_
      calc
        _ = u * (base h)^2 * factor (Fintype.card V) h t := by unfold u factor; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb t hh ht') (by positivity)
    · simp [F,flag,hh]
      positivity
  refine le_trans (sum_le_sum hl) ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_powersetCard,card_univ,Nat.cast_add,
    Nat.cast_one]
  unfold u mean
  exact le_of_eq (by ring)

omit [Nonempty V] in
lemma D_nn (h q : ℕ) (g : Draw V) : 0 ≤ D h q g := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  unfold flag
  split <;> norm_num

private lemma bad_cost (hq : 2 ≤ q) (hh : 2*q-1 ≤ h) (hs : 0 < s)
    (g : Draw V) (μ : ℝ) :
    flag (¬ Hard (graph g) (fun (_ : Fin k) _ => True) q s) * μ^2 ≤
      2 * (Z h g - μ)^2 + (2*s) * D h q g := by
  have h0 : 0 ≤ (2*s) * D h q g := mul_nonneg (by positivity) (D_nn ..)
  unfold flag
  split
  · rename_i hbad
    have h1 : Z h g ^ 2 ≤ s * D h q g := by
      by_cases hz : 0 < (cliques (graph g) h).card
      · have sym (x y) (he : graph g x y) : graph g y x := by
          exact ⟨he.1.symm, by rw [min_comm,max_comm]; exact he.2⟩
        exact (lt_of_not_ge (fun h => hbad (hard_collision sym hq hh hz h))).le
      · simp [Z,Nat.eq_zero_of_not_pos hz,mul_nonneg hs.le (D_nn h q g)]
    nlinarith [sq_nonneg (2*Z h g - μ)]
  · rw [zero_mul]
    exact add_nonneg (by positivity) h0

/-- Failure of hardness costs either variance or collisions. -/
lemma rare {u : ℝ} (hn : h ≤ Fintype.card V)
    (hq : 2 ≤ q) (hh : 2*q-1 ≤ h) (hs : 0 < s) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h2 : ∀ t, 2 ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ r)
    (hb : ∀ t, q ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ u) :
    probability (1/2) (fun R : V → V → Prop => ¬ Hard R (fun (_ : Fin k) _ => True) q s)
      ≤ 2 * (h+1:ℝ) * (r + s*u) := by
  let μ := mean (Fintype.card V) h
  have hp : 0 < μ := mul_pos (by exact_mod_cast Nat.choose_pos hn) (by unfold base; positivity)
  rw [← half_rate,probability_rate]
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [expect_mul]
  refine le_trans (expect_le_expect (fun g _ => bad_cost (k := k) hq hh hs g μ)) ?_
  rw [expect_add_distrib,← mul_expect,← mul_expect]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left ((variance h).trans (D_bound 2 hr h2)) (by norm_num))
    (mul_le_mul_of_nonneg_left (D_bound q hu hb) (by positivity)))
  unfold μ
  exact le_of_eq (by ring)

theorem plain_failure {u : ℝ} (hn : h ≤ Fintype.card V)
    (hq : 2 ≤ q) (hh : 2*q-1 ≤ h) (hs : 0 < s) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h2 : ∀ t, 2 ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ r)
    (hb : ∀ t, q ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ u) :
    probability (V := V) (1/2) (fun R => ¬ Plain k q s R) ≤
      (Fintype.card V:ℝ)^k * (1/2)^(k.choose 2) + 2 * (h+1:ℝ) * (r + s*u) := by
  refine le_trans (split_probability (by norm_num) (by norm_num) ?_)
    (add_le_add (clique_probability (by norm_num) (by norm_num) k)
      (rare (k := k) hn hq hh hs hr hu h2 hb))
  intro R _ irr hn'
  by_cases hc : hasClique R k
  · exact .inl hc
  right
  intro low
  refine hn' ⟨hc,line_bound_of_charged R hs ?_,?_⟩
  · intro F _ n π
    exact low F _ (π.proves _ hq (by simp))
  · intro F _ C hm
    exact low F C (count_to_positions irr hm)

end Ramsey.Unary.Pairs
