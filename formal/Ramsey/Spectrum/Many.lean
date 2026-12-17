module
public import Ramsey.Spectrum.Bounds

/-! # Quantitative capacity for arbitrary lists of b-bit integers -/

@[expose] public section
noncomputable section
open Finset
namespace Ramsey.Spectrum

theorem central (r : ℕ) : 2^r ≤ (2*r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega,Nat.choose_succ_succ,
      Nat.choose_symm_half,pow_succ]
    have hh : (2*r).choose r ≤ (2*r+1).choose r := Nat.choose_le_succ (2*r) r
    omega

theorem dim_le {b l : ℕ} (hl : l ≤ b/2) : dim b l ≤ (l+1)*b.choose l := by
  have h : ∀ i j, i ≤ j → j ≤ b/2 → b.choose i ≤ b.choose j := by
    intro i j h
    induction j,h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hk
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hk)
  exact (sum_le_sum (s:=range (l+1)) (fun i hi =>
    h i l (Nat.lt_succ_iff.mp (mem_range.mp hi)) hl)).trans (by simp)

theorem drop_guard {n s : ℕ} (hs : 2*s ≤ n) (q : ℕ) :
    (n+q).choose s ≤ 2^q * n.choose s := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : (n+q+1).choose s ≤ 2 * (n+q).choose s := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n+q+1-s by omega)
      rw [← Nat.choose_mul_succ_eq,mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ',mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ ih)

theorem drop_degree {n s : ℕ} (hs : n+1 ≤ 64*(s+1)) (r : ℕ) :
    (n+r).choose (s+r) ≤ 64^r * n.choose s := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (n+r+1).choose (s+r+1) ≤ 64 * (n+r).choose (s+r) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (s+r))
      rw [← Nat.add_one_mul_choose_eq,mul_comm 64,mul_assoc,mul_comm (n+r+1)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ',mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ ih)

theorem log_small {b : ℕ} (h : 1024 ≤ b) : 64 * (Nat.log 2 b + 1) ≤ b := by
  have aux (n : ℕ) (hn : 10 ≤ n) : 64 * (n+1) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have hl : 10 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by decide) h
  exact (aux _ hl).trans (Nat.pow_log_le_self _ (by omega))

theorem many_solution : ManyGoal := by
  intro b hb
  let l := b/32
  let r := Nat.log 2 b + 1
  let g := b-8*r
  let s := l-r
  have h0 : 64*r ≤ b := log_small hb
  have h1 : r ≤ l := by unfold l; omega
  have h2 : 2*s ≤ g := by unfold s l g; omega
  have h3 : g+7*r+1 ≤ 64*(s+1) := by unfold g s l; omega
  have hp : b+1 ≤ 2^r := Nat.lt_pow_succ_log_self (by decide) b
  have hq : 2^r ≤ 2*b := by
    unfold r
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
  refine ⟨g.choose s,?_,?_⟩
  · have h5 : b.choose l ≤ 64^r * (g+7*r).choose s := by
      have he := drop_degree h3 r
      rwa [show g+7*r+r = b by unfold g; omega,show s+r = l by unfold s; omega] at he
    calc
      _ ≤ (l+1)*b.choose l := dim_le (by unfold l; omega)
      _ ≤ (2*b)*(64^r*(2^(7*r)*g.choose s)) := by
        apply Nat.mul_le_mul (by unfold l; omega)
        exact h5.trans (Nat.mul_le_mul_left _ (drop_guard h2 _))
      _ = (2*b)*((2^r)^13)*g.choose s := by
        rw [show 64 = (2:ℕ)^6 by decide,← pow_mul,← pow_mul]
        rw [← mul_assoc (2^(6*r)),← pow_add,show 6*r+7*r=r*13 by omega]
        ring
      _ ≤ (2*b)*((2*b)^13)*g.choose s := by gcongr
      _ = _ := by ring
  intro D hd hn
  exact ⟨g,2*r,s,r,b,by unfold g; omega,by unfold s; omega,by unfold r; omega,
    by omega,hd,hp.trans (central _),hn⟩

end Ramsey.Spectrum
