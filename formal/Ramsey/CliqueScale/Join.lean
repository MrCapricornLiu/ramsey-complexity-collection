module
public import Ramsey.CliqueScale.Threshold
public import Ramsey.CliqueScale.Multiply
public import Ramsey.CliqueCover.Goal

/-! # Combining one lift with the coordinate and palette estimates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

open CliqueLift Real

def Sized (k x q p B r i : ℕ) : Prop :=
  ∃ N : ℕ, Built k q p B N ∧ ((x:ℝ)^r / (exp 12001)^i)^k ≤ (N:ℝ)

structure Ingredients : Prop where
  packs : PackingGoal
  cover : CliqueCover.Goal
  lift : LiftGoal

variable {k x q p B r i : ℕ}

theorem start (hk : 0 < k) : Sized k x 1 1 1 0 0 :=
  ⟨1, initial k hk, by simp⟩

lemma lists (inputs : Ingredients) {H s : ℕ} (hk : 0 < k)
    (hs : 0 < s) (hl : s ≤ k) :
    ∃ D : ℕ → ℕ, (∀ j ∈ Icc 1 H, Pack k (k/H) s j (D j)) ∧
      (∀ j ∈ Icc 1 H, j^(k/H) ≤ k^(2*s) * D j) := by
  have hh : ∀ j ∈ Icc 1 H, ∃ d, 0 < d ∧ j^(k/H) ≤ k^(2*s)*d ∧ Pack k (k/H) s j d := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    exact inputs.packs k (k/H) s j hk hs hl hj ((Nat.mul_le_mul_right _ hj').trans
      (Nat.mul_div_le _ _))
  choose! D hp using hh
  exact ⟨D,fun _ hj => (hp _ hj).2.2,fun _ hj => (hp _ hj).2.1⟩

theorem Large.step (v : Large k x) (inputs : Ingredients)
    (old : Sized k x q p B r i) (hp : 0 < p) (hB : 0 < B) (a : ℕ) (ha : 0 < a)
    (cost : x^a * (x^a * B)^2 ≤ 4*x^27) :
    Sized k x (q+p) q (x^a+1) (r+a) (i+1) := by
  obtain ⟨N,hn,hn'⟩ := old
  let H := x^a
  have hh : 4000 ≤ H := v.enough.trans (le_self_pow₀ (by have := v.enough; omega) ha.ne')
  have hh0 : 0 < H := by omega
  have hm : 2 ≤ H*B := (show 2 ≤ H by omega).trans (Nat.le_mul_of_pos_right _ hB)
  have he : (H:ℝ)*(↑(H*B):ℝ)^2 ≤ 4*(x:ℝ)^27 := by exact_mod_cast cost
  have hk := v.large
  have hl := (v.prices hh hm he).1
  obtain ⟨s,hs,hl',hc⟩ := inputs.cover (H*B) hm
  obtain ⟨hsk,hprice⟩ := v.width hh hm he hl'
  obtain ⟨D,hD,hD'⟩ := lists (H:=H) inputs hk hs hsk
  have hstep := inputs.lift k q p B N (k/H) H s D hk hp hB
    (Nat.div_pos hl hh0) hh0 hs (Nat.mul_div_le _ _) hn hc hD
  refine ⟨_,hstep,?_⟩
  have hd := loss hk hh0 hl hprice hs hD'
  rw [Nat.cast_mul,pow_add,pow_succ,mul_div_mul_comm, mul_pow]
  exact mul_le_mul hn' (by simpa [H] using hd) (by positivity) (by positivity)

end Ramsey.CliqueScale
