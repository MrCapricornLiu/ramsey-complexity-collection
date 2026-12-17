module
public import Ramsey.Local.Risk
public import Ramsey.Local.Dual
public import Ramsey.Local.Short
public import Ramsey.Local.Convert

@[expose] public section

/-! # Local representation at half the input width

The lower threshold here only rules out a single nonempty zero set
certifying a violation on a pair. The size upper bounds are on proofs.
-/

noncomputable section
open scoped Classical BigOperators
open Finset BinaryRamsey MvPolynomial
namespace Ramsey.Local

variable {m r : ℕ}

/-- Gap around the central degree on the 2m-bit cube. -/
def gap (m : ℕ) : ℕ :=
  ⌈Real.sqrt ((m:ℝ) * Real.log (32*((m:ℝ)+1)))⌉₊

theorem gap_bounds (hm : 64 ≤ m) :
    gap m ≤ m ∧
    (m:ℝ)*Real.log (8*(2*(m:ℝ)+1)) ≤ ((m:ℝ)-↑(m-gap m))^2 ∧
    16*(m+1) ≤ 2^(m-(m-gap m)) := by
  let L := Real.log (32*((m:ℝ)+1))
  have h64 : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlog : 4*L ≤ m := by
    have h₁ := Real.log_le_sub_one_of_pos
      (show 0 < 32*((m:ℝ)+1) / 2^11 by positivity)
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at h₁
    norm_num at h₁
    unfold L
    linarith [Real.log_two_lt_d9]
  have hmL : 0 ≤ (m:ℝ)*L := by positivity
  have hsmall : gap m ≤ m := by
    apply Nat.ceil_le.mpr
    have : (m:ℝ)*L ≤ (m:ℝ)^2 := by nlinarith
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,this⟩)
  have hs : (m:ℝ)*L ≤ (gap m:ℝ)^2 := by
    exact (Real.sqrt_le_iff.mp (Nat.le_ceil (Real.sqrt ((m:ℝ)*L)))).2
  have hgap : 2*L ≤ (gap m:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hlog hL, Nat.cast_nonneg (α:=ℝ) (gap m)]
  refine ⟨hsmall,?_,?_⟩
  · rw [Nat.cast_sub hsmall,sub_sub_cancel]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith : 8*(2*(m:ℝ)+1) ≤ 32*((m:ℝ)+1)))
      (by positivity)) hs
  · rw [Nat.sub_sub_self hsmall]
    have h₁ : L ≤ (gap m:ℝ) * Real.log 2 := by
      nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
        (Nat.cast_nonneg (α:=ℝ) (gap m))]
    rw [← Real.log_pow] at h₁
    have h₂ : 32*((m:ℝ)+1) ≤ 2 ^ gap m :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h₁
    exact_mod_cast (show 16*((m:ℝ)+1) ≤ 2 ^ gap m by linarith)

/-- No nonempty zero set of the indicated degree certifies a bad pair. -/
def NoLocal (g : RG m) (r : ℕ) : Prop :=
  ∀ (c : Bool) (P : MvPolynomial (Pair m) (ZMod 2)), P.totalDegree ≤ r →
    (∀ z, booleanEval P z = 0 → Bad g c z) → ∀ z, booleanEval P z ≠ 0

theorem Rich.noLocal {g : RG m} (h : Rich g r) : NoLocal g r := by
  intro c P hd hh z hz
  let f := 1 - booleanEval P
  have hf : f ∈ rm (ZMod 2) r :=
    (rm (β:=Pair m) (ZMod 2) r).sub_mem (Parity.one_V (Pair m) r)
      (booleanEval_mem_rm P hd)
  have hn : f ≠ 0 := by
    intro e
    simpa [f,hz] using congrFun e z
  obtain ⟨w,hw,hg⟩ := h f hf hn c
  have hb : booleanEval P w = 0 ∨ booleanEval P w = 1 := by
    generalize booleanEval P w = u
    fin_cases u <;> first | exact .inl rfl | exact .inr rfl
  rcases hb with he|he
  · exact hg (hh w he)
  · exact hw (by simp [f,he])

def Bounds (m : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  let t := gap m
  Unsat G ∧ ∀ g : RG m, simple g = G →
    NoLocal g (m-t) ∧ Pieces g (m+t) ∧
    ∃ n ≤ 2 * (3*m)^2 * (2^m)^4 + 1,
      Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) (m+t+1) n) ∧
      ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) (m+t+1) n, π.used.card ≤ n

/-- Polynomial-size semantic refutations and two-sided local degree bounds. -/
theorem typical (hm : 64 ≤ m) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬∀ u : Equiv.Perm (Vert m), Bounds m (reindex u G))) ≤
      2 * (1/2:ℝ)^m := by
  obtain ⟨hs,ht,hd⟩ := gap_bounds hm
  have h₁ := ramsey_first_cube (Vert m) (by omega : 2 ≤ m) (by simp [Vert])
  have h₂ := rich_simultaneous (by omega : 1 ≤ m) (Nat.sub_le m (gap m)) ht hd
  rw [← expect_simple] at h₂ ⊢
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro g _
  by_cases hbad : RamseyBad (Positions m) g
  · simp only [show Positions m = Fin (3*m) from rfl] at hbad
    unfold flag
    rw [ite_eq_left hbad]
    split_ifs <;> norm_num
  rw [show flag (RamseyBad (Fin (3*m)) g) = 0 by exact ite_eq_right hbad,zero_add]
  apply flag_mono
  intro hb
  by_contra hn
  apply hb
  intro u
  have hu := unsat_of_not_bad u g hbad
  refine ⟨hu,fun f he => ?_⟩
  have hr : Rich f (m-gap m) := by
    by_contra h
    exact hn ⟨u,f,he,h⟩
  have hp : Pieces f (m + gap m) := hr.pieces (by omega)
  obtain ⟨n,hb',⟨π⟩⟩ := hp.short (he.symm ▸ hu)
  exact ⟨hr.noLocal,hp,n,hb',⟨π⟩,single_products π⟩

end Ramsey.Local
