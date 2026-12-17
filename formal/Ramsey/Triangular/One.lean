module
public import Ramsey.Triangular.Deletion
public import Ramsey.Triangular.Caps

/-! # The one-layer case with deletion after precolouring -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
variable {t n : ℕ}

def singlePlan (t n : ℕ) : Plan t 1 n where
  expo := exposed
  drop := remove
  error _ _ := False
  test S _ e x := free x S ∧ g x e = 0
  cost k := (k:ℝ)*(16*bits t)

namespace Scale
variable {D A : ℝ} (s : Scale t 1 n D A)
include s

theorem one_step (hb : RankBounds t D) {S J e : Site n} (x : Single n t)
    (ht : S.card = t) (he : e ∈ pairs J) (hs : J ⊆ S) (hk : J.card < t) :
    growth t n J.card * two (1 - edges t + (J.card:ℝ)*(16*bits t)) *
      condAvg J x (fun z => mark (free z S ∧ g z e = 0)) ≤ two (-8*(1:ℝ) - 10*bits t) := by
  obtain ⟨hj,he'⟩ := mem_powersetCard.mp he
  have hk' : 2 ≤ J.card := he' ▸ card_le_card hj
  have hh := s.single hk' rfl
  have hc := s.unit (u := (J.card:ℝ)*(16*bits t)) hk' hk.le (v :=
    condAvg J x (fun z => mark (free z S ∧ g z e = 0))) (q := ((J.card:ℝ)-2)*t -
      (J.card:ℝ)^2/2 + 3*J.card/2 + D*(bits t)^2)
  norm_num at hc ⊢
  refine hc ?_ hh
  by_cases hg : g x e = 0
  · have hm : condAvg J x (fun z => mark (free z S ∧ g z e = 0)) ≤
        condAvg J x (fun z => mark (free z S)) :=
      ColourLoad.cond_mono (fun _ => mark_mono And.left) _
    apply hm.trans
    convert hb.three _ S J e x ht hs hj he' hg using 2
    ring
  · have hm : condAvg J x (fun z => mark (free z S ∧ g z e = 0)) = 0 := by
      rw [ColourLoad.cond_eq]
      apply expect_eq_zero
      intro y _
      exact mark_not (fun hv => hg ((same_g (x := x) (y := pin J x y)
        (fun i hi => by simp [pin,hj hi])).trans hv.2))
    rw [hm]
    exact (tp _).le

theorem single_valid (hb : RankBounds t D) : Admissible (singlePlan t n) where
  deletion := s.deletion
  rare := by
    simp [singlePlan]
  cap := by
    intro x y S hS hf hd he hc
    exact s.cap_three hS hd hc
  ordinary := by
    intro x y S hS hf hd he hc e hp hu J hj hs _
    exact ⟨⟨hf,fresh_pair x (mem_powersetCard.mp hp).2 hu⟩,class_count hd hc J hs s.lim_bounds.1⟩
  local_test := by
    intro S J e x y _ he hs _ h hx
    refine ⟨same_free h hx.1,?_⟩
    have hu := (mem_powersetCard.mp he).1
    exact (same_g (x := x) (y := y) (S := e) (fun i hi => h i (hs (hu hi)))).symm.trans hx.2
  step := by
    intro S J e x ht he hs hk
    simpa [singlePlan] using s.one_step hb x ht he hs hk

end Scale

end Ramsey.Triangular
