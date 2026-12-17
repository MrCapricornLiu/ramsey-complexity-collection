module
public import Ramsey.Transversal.AmbientGoal

/-! # Simultaneous upper obstructions for both edge signs

For each template the cost and counting estimates each use at most
1/n of failure probability. The same choice of template works for
both signs, with no independence assumption on these four events.
-/

@[expose] public section
noncomputable section
open Real Finset Filter
open scoped Classical BigOperators
namespace Ramsey.Transversal
namespace UpperProof

/-- Eventually the cost estimate applies to every template in the
logarithmic size range and contributes at most 1/n. -/
theorem cost_bounds {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 < n ∧ 8 ≤ ε * n ∧
      ∀ k : ℕ, (k:ℝ) ≤ A * bits n →
        (k:ℝ)/n ≤ ε * bits n / 4 ∧
        (k:ℝ)^2 * exp (-(ε^2*(n:ℝ)^2/512)) ≤ 1/(n:ℝ) := by
  let C := A / log 2
  let D := ε^2 / 1024
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hD : 0 < D := by unfold D; positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hn.eventually_ge_atTop (8/ε),
    hn.eventually_ge_atTop (4*A/ε), hn.eventually_ge_atTop (C^2/D^2)] with n h h₁ h₂ h₃
  have hnr : (1:ℝ) < n := by exact_mod_cast h
  have hp := zero_lt_one.trans hnr
  have hm : 0 ≤ bits n := div_nonneg (log_nonneg hnr.le) hl.le
  refine ⟨h,by rw [mul_comm]; exact (div_le_iff₀ hε).mp h₁,fun k hk => ⟨?_,?_⟩⟩
  · rw [div_le_iff₀ hp]
    linarith only [hk,mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h₂) hm]
  · have hk' : (k:ℝ) ≤ C * n := by
      refine hk.trans ?_
      rw [bits,← mul_div_assoc,show C = A/log 2 from rfl,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [log_le_sub_one_of_pos hp]) hA.le) hl.le
    have he : C^2 ≤ D^2*n := by
      rw [mul_comm]
      exact (div_le_iff₀ (sq_pos_of_pos hD)).mp h₃
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp,one_mul]
    calc
      _ ≤ (C*n)^2*n := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hk' 2) hp.le
      _ = C^2 * (n:ℝ)^3 := by ring
      _ ≤ D^2*n * (n:ℝ)^3 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (D*(n:ℝ)^2)^2 := by ring
      _ ≤ exp (D*(n:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity)
        ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) _
      _ = _ := by
        rw [sq (exp _),← exp_add]
        unfold D
        congr 1
        ring

private theorem combined {Ω : Type} [Fintype Ω] {P Q R : Ω → Prop} {p q : ℝ}
    (hp : (𝔼 x, flag (¬ P x)) ≤ p) (hq : (𝔼 x, flag (¬ Q x)) ≤ q)
    (h : ∀ x, P x → Q x → R x) : (𝔼 x, flag (¬ R x)) ≤ p+q := by
  refine le_trans ?_ (add_le_add hp hq)
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have hx := h x
  unfold flag
  split_ifs <;> norm_num
  tauto

variable {I V : Type} [Fintype I] [Fintype V] {a c A : ℝ}

/-- The two orientations are tested symmetrically and any collision
is forbidden. Every challenged pair therefore misses the reservoir. -/
theorem obstruction [Nonempty I] (H : I → I → V → V → Prop) (g : BitsGraph V) (s : Bool)
    (hk : Fintype.card I ≤ A * bits (Fintype.card V))
    (hcost : Induced (challenge H g s) c)
    (hcount : (number (challenge H g s):ℝ) <
      (Fintype.card V:ℝ)^((1-a)*(Fintype.card I:ℝ))) :
    Obstruction g s a c A := by
  refine ⟨I,inferInstance,inferInstance,challenge H g s,hk,?_,?_,hcost,hcount⟩
  · intro i j x y
    simp only [challenge,ne_comm,eq_comm,or_comm,edge,Bool.xor_comm]
  · rintro i j x y ⟨hij,hxy⟩
    exact ⟨hij,fun hr => hxy.elim hr.1 (fun he => he.2 hr.2)⟩

theorem both {V : Type} [Fintype V]
    (h : ∀ s, (𝔼 g : BitsGraph V, flag (¬ Obstruction g s a c A)) ≤
        1/(Fintype.card V:ℝ) + 1/(Fintype.card V:ℝ)) :
    (𝔼 g : BitsGraph V, flag (¬ ∀ s, Obstruction g s a c A)) ≤ 4/(Fintype.card V:ℝ) := by
  refine le_trans (combined (h false) (h true) ?_) (le_of_eq (by ring))
  intro g hf ht s
  cases s <;> assumption

end UpperProof

theorem upper_of_all (mo : MomentGoal) (co : CostGoal) (tp : TemplateGoal) : UpperGoal := by
  intro a c ha ha' hc
  obtain ⟨ε,A,hε,hA,ht⟩ := tp a c ha ha' hc
  refine ⟨A,hA,?_⟩
  filter_upwards [ht,UpperProof.cost_bounds hA hε] with n ht hn
  intro V _ hV
  subst n
  obtain ⟨I,inst,ne,H,hk,hor,hout,hexp⟩ := ht V rfl
  obtain ⟨hsize,herror⟩ := hn.2.2 (Fintype.card I) hk
  apply UpperProof.both
  intro s
  have hcost := (co s H hn.1 hε hn.2.1 hsize hor hout).trans herror
  have hcount := mo s a H hn.1 hor hexp
  exact UpperProof.combined hcost hcount (fun g => UpperProof.obstruction H g s hk)

theorem lifted_pairs {I V W : Type} (u : I → V ↪ W) (H : I → I → V → V → Prop)
    (g : BitsGraph W) (s : Bool) :
    (∀ i j x y, lifted u H g s i j x y ↔ lifted u H g s j i y x) ∧
    (∀ i j x y, lifted u H g s i j x y → i ≠ j ∧ ¬ reservoir g s (u i x) (u j y)) := by
  constructor
  · intro i j x y
    simp only [lifted,ne_comm,eq_comm,or_comm,edge,Bool.xor_comm]
  · rintro i j x y ⟨hij,hxy⟩
    exact ⟨hij,fun hr => hxy.elim hr.1 (fun he => he.2 hr.2)⟩

theorem ambient_upper_of_all (mo : AmbientMomentGoal) (co : AmbientCostGoal)
    (tp : TemplateGoal) : AmbientUpperGoal := by
  intro a c ha ha' hc
  obtain ⟨ε,A,hε,hA,ht⟩ := tp a c ha ha' hc
  refine ⟨A,hA,?_⟩
  filter_upwards [ht,UpperProof.cost_bounds hA (show 0 < ε/8 by positivity)] with n ht hn
  intro V _ hV
  subst n
  obtain ⟨I,inst,ne,H,hk,hor,hout,hexp⟩ := ht V rfl
  refine ⟨I,inst,ne,H,hk,hor,?_⟩
  intro W _ u
  obtain ⟨hsize,herror⟩ := hn.2.2 (Fintype.card I) hk
  have hh := hn.2.1
  have hsize' : (Fintype.card I:ℝ)/Fintype.card V ≤ ε*bits (Fintype.card V)/4 :=
    hsize.trans (by
      have hv : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast hn.1.le
      have hb : 0 ≤ bits (Fintype.card V) :=
        div_nonneg (log_nonneg hv) (log_nonneg (by norm_num))
      linarith only [mul_nonneg hε.le hb])
  let good := fun s g => Induced (lifted u H g s) c ∧
    (number (lifted u H g s):ℝ) < (Fintype.card V:ℝ)^((1-a)*(Fintype.card I:ℝ))
  have h (s) : (𝔼 g, flag (¬ good s g)) ≤ 1/(Fintype.card V:ℝ) + 1/Fintype.card V := by
    have hcost := co u s H hn.1 hε (by linarith only [hh]) hsize' hor hout
    have hcount := mo u s a H hn.1 hor hexp
    refine UpperProof.combined (hcost.trans (le_trans ?_ herror)) hcount (fun _ => And.intro)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [exp_le_exp]
    linarith only [show 0 ≤ ε^2 * (Fintype.card V:ℝ)^2 by positivity]
  refine le_trans (UpperProof.combined (h false) (h true) ?_) (le_of_eq (by ring))
  intro g hf ht s
  cases s <;> assumption

end Ramsey.Transversal
