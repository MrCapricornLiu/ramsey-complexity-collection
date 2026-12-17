module
public import Ramsey.Exposure.OrbitCell

/-! # Tensorizing orbit counts across all layers of one vertex -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n : ℕ} {i : Fin n} {J : Site n}

theorem fixing_insert (hi : i ∉ J) (x : Labels (Fin n) t r)
    (l : Fin r) (a : Lab t r) :
    Stable (plane (row x l) J) (plane (col x l) J)
      (fun p => L (insert i J) (update x i (update a l p))) := by
  intro b hb p
  let σ (m : Fin r) := if m = l then b else Twin.ident (t-1)
  dsimp only
  rw [← Twin.L_invariant σ _ (update x i (update a l p))]
  apply L_congr
  intro j hj
  funext m
  change update x i (update a l (b.move p)) j m =
    (σ m).move (update x i (update a l p) j m)
  rcases mem_insert.mp hj with h|h
  · subst j
    rw [update_self,update_self]
    by_cases e : m = l
    · subst m
      simp [σ]
    simp [σ,e,Twin.move_ident]
  have hj' : j ≠ i := fun e => hi (e ▸ h)
  rw [update_of_ne hj',update_of_ne hj']
  by_cases e : m = l
  · subst m
    rw [show σ l = b by simp [σ]]
    exact (b.fix_cell hb _ (plane_mem (row x l) h) (plane_mem (col x l) h)).symm
  simp [σ,e,Twin.move_ident]

theorem avg_insert (ht : 2 ≤ t) (hi : i ∉ J) (x : Labels (Fin n) t r) :
    (𝔼 v : Lab t r, L (insert i J) (update x i v)) =
      condAvg J x (L (insert i J)) := by
  have := label_ne ht r
  rw [avg_eq,avg_update i (fun y => L (insert i J) (pin J x y))]
  symm
  apply Eq.trans _ (Fintype.expect_const (ι:=Labels (Fin n) t r)
    (𝔼 v, L (insert i J) (update x i v)))
  refine expect_congr rfl fun y _ => expect_congr rfl fun v _ => L_congr ?_
  intro j hj
  rcases mem_insert.mp hj with h|h
  · subst j
    rw [fresh hi,update_self,update_self]
  rw [pinned h,update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]

def extra (x : Labels (Fin n) t r) (J : Site n) (i : Fin n) (l : Fin r) :=
  fee J.card (plane (row x l) J) (row x l i) +
  fee J.card (plane (col x l) J) (col x l i)

theorem extra_sum (hi : i ∉ J) (x : Labels (Fin n) t r) :
    ∑ l, extra x J i l = 2*r*(J.card+2) + (t-1)*(g x (insert i J) - g x J) := by
  let s (l : Fin r) := stall (plane (row x l) J) (row x l i) +
    stall (plane (col x l) J) (col x l i)
  have hg : g x (insert i J) = g x J + ∑ l, s l := by
    unfold g
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [nu_insert _ hi,nu_insert _ hi]
    unfold s
    omega
  have hr : 2*r*(J.card+2) = ∑ _l : Fin r, 2*(J.card+2) := by simp; ring
  rw [hg,Nat.add_sub_cancel_left,hr,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  unfold extra fee s
  ring

theorem vertex_orbit (ht : 2 ≤ t) (hi : i ∉ J) (x : Labels (Fin n) t r) :
    L (insert i J) x ≤
      (2:ℝ)^(2*r*(J.card+2) + (t-1)*(g x (insert i J) - g x J)) *
        condAvg J x (L (insert i J)) := by
  have := cells_nonempty (t-1) 0 (by omega)
  let f (v : Lab t r) := L (insert i J) (update x i v)
  let c (l : Fin r) := (2:ℝ)^(extra x J i l)
  have h := tensor (x i) f c (fun _ => by unfold c; positivity) (fun l y he => by
    have u := cell_orbit (plane_rank (row x l) J) (plane_rank (col x l) J)
      (fixing_insert hi x l y) (fun _ => L_nn _ _) (x i l)
    rw [← he,update_eq_self] at u
    rw [he] at u
    exact u)
  unfold f c at h
  rw [update_eq_self,prod_pow_eq_pow_sum,extra_sum hi,avg_insert ht hi] at h
  exact h

theorem insert_bound (ht : 2 ≤ t) (hi : i ∉ J) (x : Labels (Fin n) t r) :
    L (insert i J) x ≤
      (2:ℝ)^(2*r*(J.card+2) + (t-1)*(g x (insert i J) - g x J)) *
        ((t:ℝ)^(J.card+1) * L J x) := by
  have hu := projection ht J (insert i J) x
  rw [card_insert_of_notMem hi,inter_eq_right.mpr (subset_insert _ _)] at hu
  exact (vertex_orbit ht hi x).trans (mul_le_mul_of_nonneg_left hu (by positivity))

end Ramsey.Exposure
