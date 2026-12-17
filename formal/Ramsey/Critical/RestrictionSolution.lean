module
public import Ramsey.Critical.Repeat

/-! # Pairing the marked positions

Choose one more position than the size of the homogeneous set. At
least two of the chosen positions carry the distinguished vertex.
Peel off two positions at a time. If there are fewer than two marks
on the remainder, one new test detects all possible cases.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Submodule Finset BinaryRamsey
namespace Ramsey.Critical
open Parity (K Func Point)

variable {m : ℕ} {g : RG m} {R : Finset (Vert m)} {v : Vert m} {c : Bool}
  {i j : Positions m} {z : Point (Positions m)} {x : Positions m → Vert m}

def meetAt (v : Vert m) (i j : Positions m) : Func (Variable m) :=
  fun a => if (fun b => a (some (i,b))) = v ∧ (fun b => a (some (j,b))) = v
    then 1 else 0

theorem meetAt_mem (g : RG m) (v : Vert m) (h : i ≠ j) :
    meetAt v i j ∈ span K (Core.inputs (Core.signed g)) := by
  have he (s t : Positions m) (hst : s < t) :
      meetAt v s t ∈ Core.inputs (Core.signed g) := by
    refine ⟨(⟨(s,t),hst⟩,v,v),?_⟩
    funext a
    simp only [Function.comp_apply,Core.signed_eq,booleanEval_ramseyInput]
    simp [meetAt]
  apply subset_span
  rcases lt_or_gt_of_ne h with h'|h'
  · exact he i j h'
  have hs : meetAt v i j = meetAt v j i := by
    funext a
    simp [meetAt,and_comm]
  exact hs.symm ▸ he j i h'

theorem meetAt_apply (hp : Pattern R v z x) (c : Bool) (s t : Positions m) :
    meetAt v s t (chooseBranch c x) =
      if z s = true ∧ z t = true then 1 else 0 := by
  change (if x s = v ∧ x t = v then (1:K) else 0) = _
  simp only [hp.2.1]

def pairTest (v : Vert m) (i j : Positions m) (D : Finset (Positions m)) :=
  meetAt v i j + ∑ t ∈ D, (meetAt v i t + meetAt v j t)

theorem pairTest_mem (g : RG m) (v : Vert m) (h : i ≠ j)
    {D : Finset (Positions m)} (hi : i ∉ D) (hj : j ∉ D) :
    pairTest v i j D ∈ span K (Core.inputs (Core.signed g)) := by
  unfold pairTest
  apply Submodule.add_mem _ (meetAt_mem g v h)
  exact Submodule.sum_mem _ fun t ht => Submodule.add_mem _
    (meetAt_mem g v (ne_of_mem_of_not_mem ht hi).symm)
    (meetAt_mem g v (ne_of_mem_of_not_mem ht hj).symm)

theorem pairTest_apply (hp : Pattern R v z x) (c : Bool) (i j : Positions m)
    (D : Finset (Positions m)) :
    pairTest v i j D (chooseBranch c x) =
      (if z i = true ∧ z j = true then 1 else 0) +
      ((D.filter fun t => z t = true).card : K) *
        ((if z i = true then 1 else 0) + (if z j = true then 1 else 0)) := by
  rw [pairTest,Pi.add_apply,meetAt_apply hp,Finset.sum_apply]
  congr 1
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [Pi.add_apply,meetAt_apply hp,meetAt_apply hp]
  cases z t <;> simp

theorem pairTest_hits (hp : Pattern R v z x) (c : Bool) {D : Finset (Positions m)}
    (hi : i ∉ D) (hj : j ∉ D) (h : i ≠ j)
    (hall : 2 ≤ ((insert i (insert j D)).filter fun t => z t = true).card)
    (hfew : (D.filter fun t => z t = true).card < 2) :
    pairTest v i j D (chooseBranch c x) ≠ 0 := by
  rw [pairTest_apply hp]
  let E := D.filter fun t => z t = true
  have hz : E.card = 0 ∨ E.card = 1 := by change E.card < 2 at hfew; omega
  have qi : i ∉ E := by simp [E,hi]
  have qj : j ∉ E := by simp [E,hj]
  have qij : i ∉ insert j E := by simp [h,qi]
  dsimp only [E] at qi qj qij hz
  rw [filter_insert,filter_insert] at hall
  cases ei : z i <;> cases ej : z j <;> rcases hz with h0|h0 <;>
    simp only [ei,ej,Bool.false_eq_true,ite_false,ite_true,card_insert_of_notMem qi,
      card_insert_of_notMem qj,card_insert_of_notMem qij,h0] at hall ⊢ <;>
      first | contradiction | omega | decide

theorem paired_cover (g : RG m) (v : Vert m) (S : Finset (Positions m)) :
    ∃ T : Finset (Func (Variable m)), T.card ≤ S.card / 2 ∧
      (∀ f ∈ T, f ∈ span K (Core.inputs (Core.signed g))) ∧
      ∀ (R : Finset (Vert m)) (c : Bool) z x, Pattern R v z x →
        2 ≤ (S.filter fun t => z t = true).card →
        ∃ f ∈ T, f (chooseBranch c x) ≠ 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : 1 < S.card
    · obtain ⟨i,hi,j,hj,h⟩ := one_lt_card.mp hs
      let D := (S.erase i).erase j
      have hiD : i ∉ D := by simp [D]
      have hjD : j ∉ D := by simp [D]
      have e : insert i (insert j D) = S := by
        rw [show D = (S.erase i).erase j from rfl,
          insert_erase (mem_erase.mpr ⟨h.symm,hj⟩),insert_erase hi]
      have hc : S.card = D.card + 2 := by
        rw [← e,card_insert_of_notMem (show i ∉ insert j D by simp [hiD,h]),
          card_insert_of_notMem hjD]
      obtain ⟨T,ht,htm,hcov⟩ := ih D
        ((erase_subset j (S.erase i)).trans_ssubset (erase_ssubset hi))
      refine ⟨insert (pairTest v i j D) T,?_,?_,?_⟩
      · have := card_insert_le (pairTest v i j D) T
        omega
      · intro f hf
        rcases mem_insert.mp hf with rfl|hf
        · exact pairTest_mem g v h hiD hjD
        exact htm _ hf
      intro R c z x hp hall
      by_cases hd : 2 ≤ (D.filter fun t => z t = true).card
      · obtain ⟨f,hf,hf'⟩ := hcov R c z x hp hd
        exact ⟨f,mem_insert_of_mem hf,hf'⟩
      rw [← e] at hall
      exact ⟨_,mem_insert_self _ _,pairTest_hits hp c hiD hjD h hall (lt_of_not_ge hd)⟩
    refine ⟨∅,by simp,by simp,?_⟩
    intro R c z x _ hall
    have := card_filter_le S (fun t => z t = true)
    omega

theorem restriction_solution : RestrictionGoal := by
  intro m g R v c h hv hr
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show R.card + 1 ≤ (univ : Finset (Positions m)).card by simpa [Positions] using hr)
  obtain ⟨T,ht,htm,hcov⟩ := paired_cover g v S
  have hon : OnBall R v c T := by
    intro z x hp hz
    apply hcov R c z x hp
    have hle : (S.filter fun t => ¬z t = true).card ≤ hammingDist (fun _ => true) z := by
      apply card_le_card
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,Ne.symm (mem_filter.mp ht).2⟩
    have := card_filter_add_card_filter_not (s:=S) (fun t => z t = true)
    omega
  have := ball_lower h hv htm hon
  constructor
  · exact ⟨T,by omega,htm,hon⟩
  rintro k ⟨U,rfl,hm,hu⟩
  have := ball_lower h hv hm hu
  omega

end Ramsey.Critical
