module
public import Ramsey.Near.Cost

/-! # Near-minimum sizes at the local threshold, simultaneously in all labelings -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Finset Module
namespace Ramsey.Near
open Parity (K V)
open Local

variable {m r : ℕ}

theorem gap_lt (hm : 64 ≤ m) : gap m < m := by
  let L := Real.log (32*((m:ℝ)+1))
  have h64 : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 4*L ≤ m := by
    have h₁ := Real.log_le_sub_one_of_pos
      (show 0 < 32*((m:ℝ)+1) / 2^11 by positivity)
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at h₁
    norm_num at h₁
    unfold L
    linarith [Real.log_two_lt_d9]
  suffices gap m ≤ m-1 by omega
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  change (m:ℝ)*L ≤ ((m:ℝ)-1)^2
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) m)]

theorem check_bound (hm : 64 ≤ m) :
    4*(2*m+1)*checks m (m-gap m) ≤ (2^m)^2 := by
  let r := m-gap m
  let A := (univ : Finset (Pair m)).powerset.filter (fun s => s.card ≤ r)
  have hr : finrank K (V (Pair m) r) ≤ A.card := by
    have h : V (Pair m) r = Submodule.span K ↑(A.image (bitMon K)) := by
      unfold V rm
      congr 1
      ext g
      simp [A,eq_comm]
    rw [h]
    exact (finrank_span_finset_le_card (R:=K) _).trans card_image_le
  have hle : checks m r ≤ 2*A.card := by
    unfold checks Check
    rw [Subspace.dual_finrank_eq,finrank_prod,two_mul]
    exact Nat.add_le_add ((Submodule.finrank_mono
      (Parity.V_mono (Pair m) (Nat.sub_le r 1))).trans hr) hr
  obtain ⟨_,ht,_⟩ := gap_bounds hm
  calc
    _ ≤ 4*(2*m+1)*(2*A.card) := Nat.mul_le_mul_left _ hle
    _ = 8*(2*m+1)*A.card := by ring
    _ ≤ 2^(2*m) := ball_small (by omega) (Nat.sub_le _ _) ht
    _ = _ := by rw [← pow_mul,Nat.mul_comm 2]

theorem result {G : SimpleGraph (Vert m)} (hm : 65536 ≤ m) (h : Mass.Tight m G) :
    Result m G := by
  obtain ⟨u,hu,hc,_⟩ := Core.typical_minimum h
  refine ⟨h,u,hu,hc,?_⟩
  intro g hg
  have hs := rich (h.1.2 g hg).1
  obtain ⟨w,hw,hw',_⟩ := Core.least_exists g (hg.symm ▸ h.1.1)
  rw [hg] at hw'
  obtain rfl := hu.unique hw'
  have ht := gap_lt (by omega : 64 ≤ m)
  obtain ⟨v,hv,hv',hd⟩ := deterministic (d:=m+gap m) hw.1 hs
    (by omega) (by omega) (by omega)
  have hp : Fintype.card (Pairs m) = (3*m).choose 2 := by
    unfold Pairs
    rw [Fintype.card_subtype,Fintype.card_product_filter_lt]
    simp [Position]
  refine ⟨v,hv,?_,hd⟩
  apply (Nat.mul_le_mul_left _ hv').trans
  rw [Nat.mul_add,hp,mul_left_comm (4*(2*m+1))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (check_bound (by omega : 64 ≤ m))) _

theorem solution : Goal := by
  intro m hm
  refine le_trans ?_ (Mass.tight_typical hm)
  apply Finset.expect_le_expect
  intro G _
  apply flag_mono
  exact fun hb h => hb (fun u => result hm (h u))

end Ramsey.Near
