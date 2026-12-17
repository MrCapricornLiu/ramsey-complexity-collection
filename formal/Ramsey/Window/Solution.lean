module
public import Ramsey.Window.Claim
public import Ramsey.Window.Universal
public import Ramsey.Window.Parameters
public import Ramsey.Window.Ends

/-! # A logarithmic window with both ends attained to additive constants -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open MvPolynomial
open BinaryRamsey

variable {m : ℕ}

theorem joint_at (hm : 528 ≤ m) {e κ : ℝ} (h : Estimates m e κ) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬(Uniform G ∧ Both G))) ≤ 3 * (1/2:ℝ)^m := by
  have hb := add_le_add (universal_at hm h) (both_size (m:=m) (by omega))
  rw [← expect_add_distrib] at hb
  refine le_trans ?_ (hb.trans_eq (by ring))
  apply expect_le_expect
  intro G _
  unfold flag
  split_ifs <;> norm_num
  all_goals tauto

theorem solution : Goal := by
  unfold Goal
  filter_upwards [Filter.eventually_ge_atTop 528,estimates] with m hm he
  obtain ⟨e,κ,h⟩ := he
  exact joint_at hm h

theorem realize (G : SimpleGraph (Vert m)) : ∃ g : RG m, simple g = G := by
  let g : RG m := fun x y => if name x < name y then decide (G.Adj x y) else false
  refine ⟨g,?_⟩
  ext x y
  rw [simple_adj]
  rcases lt_trichotomy (name x) (name y) with h|h|h
  · simp [edge,g,h,h.not_gt]
  · have he : x = y := (Fintype.equivFin _).injective h
    simp [edge,he]
  · simp [edge,g,h,h.not_gt,G.adj_comm y x]

theorem violation_iff (g : RG m) (c : Bool) (z : Point m) :
    violation (simple g) c z ↔ Bad g c z := by
  have he (u v) : decide ((simple g).Adj u v) = edge g u v := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,simple_adj]
  simp [violation,Bad,he]

theorem degree_eq (g : RG m) (c : Bool) (z : Point m) :
    degree (simple g) c z = sInf {d | Cert g c z d} := by
  simp only [degree,violation_iff,Cert]

theorem pos_degree {g : RG m} {c : Bool} {z : Point m} {r d : ℕ}
    (hl : NoLocal g r) (hc : Cert g c z d) : r < d := by
  obtain ⟨P,hp,hz,hs⟩ := hc
  by_contra! h
  have hd : (1-P).totalDegree ≤ r :=
    (totalDegree_sub _ _).trans (max_le (by simp) (hp.trans h))
  apply hl c (1-P) hd _ z
  · simp [booleanEval] at hz ⊢
    exact sub_eq_zero.mpr hz.symm
  intro w hw
  apply hs w
  rw [booleanEval,map_sub,map_one,sub_eq_zero] at hw
  exact hw.symm

theorem window {G : SimpleGraph (Vert m)} (hu : Uniform G) (hb : Both G) :
    WindowBounds G := by
  have data (u : Equiv.Perm (Vert m)) (g : RG m) (he : simple g = reindex u G)
      (c : Bool) (z : Point m) (hz : Bad g c z) :
      Cert g c z (degree (simple g) c z) ∧
      m < degree (simple g) c z + (bits m + 2) ∧
      degree (simple g) c z ≤ m + bits m + 2 := by
    obtain ⟨hl,hp,_⟩ := (hu u).2 g he
    have hi : Cert g c z (m+(bits m+2)) := hp c z hz
    rw [degree_eq]
    have hm : Cert g c z (sInf {d | Cert g c z d}) :=
      Nat.sInf_mem (s:={d | Cert g c z d}) ⟨_,hi⟩
    have h₁ := pos_degree hl hm
    have h₂ := Nat.sInf_le (s:={d | Cert g c z d}) hi
    exact ⟨hm,by omega,by omega⟩
  constructor
  · intro u c z hz
    obtain ⟨g,he⟩ := realize (reindex u G)
    rw [← he] at hz ⊢
    exact (data u g he c z ((violation_iff g c z).mp hz)).2
  obtain ⟨u,hu'⟩ := hb
  obtain ⟨g,he⟩ := realize (reindex u G)
  refine ⟨u,fun c => ?_⟩
  obtain ⟨z,w,hz,hw,h₁,h₂,h₃,h₄⟩ := hu' g he c
  rw [← he]
  refine ⟨z,w,hz,hw,(violation_iff _ _ _).mpr h₁,(violation_iff _ _ _).mpr h₂,?_,
    h₄ _ (data u g he c w h₂).1⟩
  rw [degree_eq]
  exact Nat.sInf_le (s:={d | Cert g c z d}) h₃

theorem direct : DirectGoal := by
  unfold DirectGoal
  filter_upwards [solution] with m hm
  refine le_trans ?_ hm
  exact expect_le_expect fun G _ => flag_mono fun h h' => h ⟨h'.1,window h'.1 h'.2⟩

end Ramsey.Window
