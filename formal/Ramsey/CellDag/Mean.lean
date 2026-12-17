module
public import Ramsey.CellDag.Embedding
public import Ramsey.CellDag.Averages
public import Ramsey.CellRank.Basic
public import Ramsey.Window.Parameters

/-! # Average rank loss of one random graph row -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open Local (Bad Rich)
open Parity CellRank Window

variable {m n : ℕ}

def picked (x : Vert m → Bool) (c : Bool) : Finset (Vert m) :=
  univ.filter fun v => x v = c

theorem rich_interp (he : rows m = n + 1) (e : Fin m ↪ Local.Pair n)
    {g : RG (n+1)} (hg : Rich g (rateDeg (n+1))) (c : Bool) :
    Interp (high m) (picked (readEdge g ∘ pairAt e) c) := by
  have hh : ∀ f ∈ V (Local.Pair (n+1)) (rateDeg (n+1)), f ≠ 0 →
      ∃ z, f z ≠ 0 ∧ ¬Bad g (!c) z := fun f hf hn => hg f hf hn (!c)
  have hd : Fintype.card (Local.Pair (n+1)) ≤ high m + rateDeg (n+1) + 1 := by
    rw [Window.card_pair, high,he,rateDeg,bits]
    omega
  intro x _
  obtain ⟨f,hf,h⟩ := interpolate_pinned (Bad g (!c)) hh hd (subpoint e x)
  refine ⟨f ∘ subpoint e, substitute_V _ (subpoint_linear e) hf,?_⟩
  intro y hy
  have hrow := (mem_filter.mp hy).2
  rw [comp_apply,readEdge,ite_eq_right (pair_ne e y y)] at hrow
  have hb : Bad g (!c) (subpoint e y) :=
    Or.inr (by change edge g (pairAt e y).1 (pairAt e y).2 ≠ _; simp [hrow])
  simp only [comp_apply,h _ hb,(subpoint_inj e).eq_iff]

theorem mean_picked (m : ℕ) (c : Bool) (h : 528 ≤ rows m)
    {a b : ℝ} (he : Estimates (rows m) a b) :
    (𝔼 x : Vert m → Bool, (gap (high m) (picked x c) : ℝ)) ≤ 1 := by
  let n := (m+1)/2
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Local.Pair n) by
      rw [Fintype.card_fin,Window.card_pair]; unfold n; omega)
  have hw := word_uniform (pairAt_inj e) (fun i j h => False.elim (pair_ne e j i (congrArg Prod.fst h)))
    (fun x => (gap (high m) (picked x c) : ℝ))
  refine le_trans (b:=𝔼 g : RG (rows m), (gap (high m) (picked (readEdge g ∘ pairAt e) c) : ℝ)) hw.symm.le ?_
  refine le_trans (b:=𝔼 g : RG (rows m),
      (2:ℝ)^m * flag (¬Rich g (rateDeg (rows m)))) ?_ ?_
  · apply expect_le_expect
    intro g _
    by_cases hg : Rich g (rateDeg (rows m))
    · have hg' : gap (high m) (picked (readEdge g ∘ pairAt e) c) = 0 :=
        gap_zero.mpr (rich_interp (m:=m) rfl e hg c)
      simp [flag,hg,hg']
    rw [flag,ite_eq_left hg,mul_one]
    exact_mod_cast (gap_le_card _ _).trans ((card_le_univ _).trans_eq (card_vert m))
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (rich_bound h he) (by positivity : (0:ℝ) ≤ 2^m)).trans ?_
  have hx : m ≤ rows m * 2^(rows m) + rows m := by
    have h₁ := Nat.mul_le_mul_left (rows m) (show 1 ≤ 2^(rows m) by exact Nat.one_le_two_pow)
    have h₂ : m ≤ 2*rows m := by unfold rows; omega
    omega
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ (by norm_num) hx

end Ramsey.CellDag
