module
public import Ramsey.Transversal.StepGoal

/-! # Logarithmic count by induction on the remaining positions

Choose a position of maximal priority. The child scores are averaged
under the full label distribution. The reserve and the expected cost
of failed checks together bound the cumulative error in this recursion.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal
namespace SamplingProof

variable {I V : Type} [Fintype I] [Fintype V]
  {K : ℕ} {m κ η δ ρ U : ℝ}

/-- A failed check uses the unconditional lower bound. Charging one
extra unit to each failure lets us average over all children at once. -/
private theorem child_mean {p : V → ℝ} (hp : Dist K p)
    {c L e r : ℝ} {n : ℕ} (hc : 0 ≤ c) (hL : 0 ≤ L) (he : 0 ≤ e)
    {R Z : V → ℝ} {bad : V → Prop}
    (hr : ∀ x, 0 ≤ R x) (hr' : av p R ≤ r)
    (hb : av p (fun x => flag (bad x)) ≤ e)
    (hf : ∀ x, -L ≤ Z x)
    (hg : ∀ x, ¬bad x → -c - L * (R x + n*e) ≤ Z x) :
    -c - L * (r + (n+1:ℝ)*e) ≤ av p Z := by
  have point (x : V) : -c - L * (R x + n*e + flag (bad x)) ≤ Z x := by
    by_cases h : bad x
    · rw [flag, ite_eq_left h]
      refine le_trans ?_ (hf x)
      have h₁ : 1 ≤ R x + n*e + 1 :=
        le_add_of_nonneg_left (add_nonneg (hr x) (mul_nonneg (Nat.cast_nonneg _) he))
      linarith only [hc, mul_le_mul_of_nonneg_left h₁ hL]
    · rw [flag, ite_eq_right h, add_zero]
      exact hg x h
  refine le_trans ?_ (av_mono hp point)
  rw [av_sub, av_const hp, av_mul, av_add, av_add, av_const hp]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hr', hb]) hL)

omit [Fintype I] in
private theorem charges_nonneg (D : I → I → V → V → Prop) (hm : 0 < m)
    (i j : I) : 0 ≤ charges D m i j := by
  unfold charges
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity)
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => (flag_box _).1)

/-- When the reserve is at least one, the score floor suffices.
Each remaining step adds one failure probability to the error bound.
The estimate holds at every stable state. -/
private theorem lower [Nonempty I] [Nonempty V] [DecidableEq I]
    (res : ReserveGoal) (count : CountGoal) (step : StepGoal)
    (D : I → I → V → V → Prop)
    (C : Control (Fintype.card V) (Fintype.card I) K m κ δ ρ U)
    (hsymm : ∀ i j x y, D i j x y ↔ D j i y x)
    (hfill : ∀ i j, i ≠ j → CanFill (D i j) K δ)
    (P : Plan (charges D m) κ η)
    (S : Finset I) (w : I → V → ℝ) (s : I → ℝ) (hst : Stable D m κ ρ U S w s) :
    -((∑ j ∈ S, (1-P.F j)) * log (Fintype.card V)) -
      Fintype.card I * log (Fintype.card V) *
        (reserve P m δ ρ S s + S.card * (32*(Fintype.card I:ℝ)^2*δ/ρ)) ≤ score D S w := by
  obtain ⟨_, hr, safe, update⟩ := res (V := V) C (charges_nonneg D C.m_pos) P
  obtain ⟨floor_bound, empty, _, jensen⟩ := count D
  obtain ⟨_, next⟩ := step D C hsymm hfill P
  let L := log (Fintype.card V)
  let B := Fintype.card I * L
  let e := 32*(Fintype.card I:ℝ)^2*δ/ρ
  let cost := fun T : Finset I => (∑ j ∈ T, (1-P.F j)) * L
  have hL : 0 < L := C.log_pos
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hL.le
  have he : 0 ≤ e := by
    have := C.prec
    have := C.tol
    unfold e
    positivity
  have hc (T : Finset I) : 0 ≤ cost T :=
    mul_nonneg (sum_nonneg fun j _ => sub_nonneg.mpr (P.hi j)) hL.le
  have hf (T : Finset I) (v : I → V → ℝ) : -B ≤ score D T v := by
    simpa only [B, L, neg_mul] using floor_bound T v
  change -cost S - B * (reserve P m δ ρ S s + S.card * e) ≤ score D S w
  induction S using Finset.strongInductionOn generalizing w s with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · by_cases hsafe : reserve P m δ ρ S s < 1
      · obtain ⟨i, hi, hmax⟩ := S.exists_max_image P.priority hs
        obtain ⟨p, w', Y, bad, hp, hprice, hactive, hy, hd, hbad, hgood⟩ :=
          next S w s i hi hst (safe S s hsafe)
        let T := S.erase i
        let s' := fun x j => s j + Y x j
        let R := fun x => reserve P m δ ρ T (s' x)
        let Z := fun x => score D T (w' x)
        have hR : av p R ≤ reserve P m δ ρ S s :=
          update S s i p Y hi hmax hp hy hd
        have hZ : -cost T - B * (reserve P m δ ρ S s + (T.card+1:ℝ)*e) ≤ av p Z := by
          refine child_mean hp (hc T) hB he (fun x => hr T (s' x)) hR hbad
            (fun x => hf T (w' x)) ?_
          intro x hx
          exact ih T (erase_ssubset hi) (w' x) (s' x) (hgood x hx)
        have hsize : (S.card:ℝ) = T.card + 1 := by
          exact_mod_cast (card_erase_add_one hi).symm
        have hcost : cost S = cost T + (1-P.F i)*L := by
          unfold cost T
          rw [← sum_erase_add S _ hi, add_mul]
        have hj : av p Z - price p ≤ score D S w :=
          jensen S w i p w' (fun x => (hp.2 x).1) hp.1 hactive
        change price p ≤ (1-P.F i)*L at hprice
        rw [hsize, hcost]
        linarith only [hZ, hj, hprice]
      · have hge : 1 ≤ reserve P m δ ρ S s + S.card*e :=
          (not_lt.mp hsafe).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) he))
        exact le_trans (by linarith only [hc S, mul_le_mul_of_nonneg_left hge hB]) (hf S w)
    · rw [not_nonempty_iff_eq_empty.mp hs]
      refine le_trans ?_ (empty w)
      exact sub_nonpos.mpr ((neg_nonpos.mpr (hc ∅)).trans
        (mul_nonneg hB (add_nonneg (hr _ _) (mul_nonneg (Nat.cast_nonneg _) he))))

end SamplingProof

/-- Combine the reserve, the logarithmic counting estimate, and
the local step at the initial uniform weights. -/
theorem sampling_of_all (res : ReserveGoal) (count : CountGoal) (step : StepGoal) :
    SamplingGoal := by
  intro I V _ _ _ _ D K m κ η δ ρ U C hsymm hfill P
  have hstart := (step D C hsymm hfill P).1
  have h := SamplingProof.lower res count step D C hsymm hfill P _ _ _ hstart
  rw [card_univ, (count D).2.2.1] at h
  have hr := (res (V := V) C (SamplingProof.charges_nonneg D C.m_pos) P).1
  have hc := mul_le_mul_of_nonneg_right P.cost C.log_pos.le
  have hb := mul_le_mul_of_nonneg_left hr (mul_nonneg
    (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ Fintype.card I) C.log_pos.le)
  unfold defect
  linarith only [h, hc, hb]

end Ramsey.Transversal
