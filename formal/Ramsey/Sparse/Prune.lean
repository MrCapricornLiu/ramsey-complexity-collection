module
public import Ramsey.Sparse.Model

@[expose] public section

/-! # Pruning long terms by a partial assignment

Maintain a strict exponential bound on the number of long surviving terms.
A free step preserves this bound. A paid step eliminates a sufficient fraction
of these terms by setting a frequent literal to false.
-/

noncomputable section
open scoped Classical
open Finset Function
namespace Ramsey.Sparse

variable {σ : Type} {b : ℕ} {z : ℝ}

/-- Count incidences of terms with free literals in both directions.
The strict size inequality also guarantees that the chosen literal occurs. -/
private theorem frequent [Fintype σ] (B : Finset (Term σ)) (S : Finset σ)
    (hB : B.Nonempty) (hfree : ∀ T ∈ B, b < (free S T).card)
    (hz : 0 < z) (hd : z * (2 * (Fintype.card σ : ℝ)) ≤ b) :
    ∃ i ∉ S, ∃ c : Bool, z * B.card < ((B.filter fun T => (i,c) ∈ free S T).card : ℝ) := by
  have count (T : Term σ) : ((free S T).card : ℝ) =
      ∑ l : σ × Bool, if l ∈ free S T then (1 : ℝ) else 0 := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  have hsum : (∑ _l : σ × Bool, z * B.card) <
      ∑ l : σ × Bool, ((B.filter fun T => l ∈ free S T).card : ℝ) := by
    calc
      _ = z * (2 * (Fintype.card σ : ℝ)) * B.card := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_ofNat]
        ring
      _ ≤ (b : ℝ) * B.card := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
      _ = ∑ _T ∈ B, (b : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ < ∑ T ∈ B, ((free S T).card : ℝ) :=
        sum_lt_sum_of_nonempty hB fun T hT => Nat.cast_lt.mpr (hfree T hT)
      _ = _ := by
        simp_rw [count]
        rw [sum_comm]
        simp only [sum_boole]
  obtain ⟨⟨i,c⟩, _, h⟩ := exists_lt_of_sum_lt hsum
  refine ⟨i, ?_, c, h⟩
  have hp : 0 < (B.filter fun T => (i,c) ∈ free S T).card :=
    Nat.cast_pos.mp ((mul_nonneg hz.le (Nat.cast_nonneg _)).trans_lt h)
  obtain ⟨T,hT⟩ := card_pos.mp hp
  exact (mem_filter.mp (mem_filter.mp hT).2).2

private def long (Γ : Finset (Term σ)) (b : ℕ) (S : Finset σ) (x : Point σ) :=
  Γ.filter fun T => alive S x T ∧ b < (free S T).card

/-- Fixing a fresh variable cannot revive a term or increase its number of
free literals. -/
private theorem long_subset (Γ : Finset (Term σ)) (b : ℕ) {S : Finset σ}
    (x : Point σ) {i : σ} (hi : i ∉ S) (c : Bool) :
    long Γ b (insert i S) (update x i c) ⊆ long Γ b S x := by
  intro T hT
  obtain ⟨hg, ha, hf⟩ := mem_filter.mp hT
  refine mem_filter.mpr ⟨hg, ?_, hf.trans_le (card_le_card ?_)⟩
  · intro l hl hs
    have h := ha l hl (mem_insert_of_mem hs)
    rwa [update_of_ne (ne_of_mem_of_not_mem hs hi)] at h
  · intro l hl
    obtain ⟨h, hn⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨h, fun hs => hn (mem_insert_of_mem hs)⟩

/-- Setting a literal to false removes every term containing it. This includes
terms that also contain the opposite literal. -/
private theorem long_drop (Γ : Finset (Term σ)) (b : ℕ) {S : Finset σ}
    (x : Point σ) {i : σ} (hi : i ∉ S) (c : Bool)
    (hf : z * (long Γ b S x).card <
      (((long Γ b S x).filter fun T => (i,c) ∈ free S T).card : ℝ)) :
    ((long Γ b (insert i S) (update x i (!c))).card : ℝ) <
      (1-z) * (long Γ b S x).card := by
  let B := long Γ b S x
  let B' := long Γ b (insert i S) (update x i (!c))
  have sub : B' ⊆ B.filter fun T => (i,c) ∉ free S T := by
    intro T hT
    refine mem_filter.mpr ⟨long_subset Γ b x hi (!c) hT, ?_⟩
    intro h
    have he : update x i (!c) i = c :=
      (mem_filter.mp hT).2.1 (i,c) (mem_filter.mp h).1 (mem_insert_self i S)
    simp at he
  have hsize : (B.filter fun T => (i,c) ∈ free S T).card + B'.card ≤ B.card := by
    exact (Nat.add_le_add_left (card_le_card sub) _).trans_eq
      (B.card_filter_add_card_filter_not fun T => (i,c) ∈ free S T)
  have hsize' : ((B.filter fun T => (i,c) ∈ free S T).card : ℝ) + B'.card ≤ B.card := by
    exact_mod_cast hsize
  change z * B.card < ((B.filter fun T => (i,c) ∈ free S T).card : ℝ) at hf
  change (B'.card : ℝ) < (1-z) * B.card
  linarith

/-- Prune a common family of terms under an arbitrary state invariant. The
chosen value of a new variable costs nothing, and its opposite costs one
unit of the budget. At least one of those two moves must be available. -/
theorem prune {σ : Type} [Fintype σ] {b L : ℕ} {z : ℝ} (Γ : Finset (Term σ))
    (P : Finset σ → Point σ → ℕ → Prop) (h0 : P ∅ (fun _ => false) 0)
    (step : ∀ S x t, P S x t → t < L → ∀ i ∉ S, ∀ c : Bool,
      P (insert i S) (Function.update x i c) t ∨
      P (insert i S) (Function.update x i (!c)) (t+1))
    (hz : 0 < z) (hsmall : z ≤ 1) (hd : z * (2 * (Fintype.card σ : ℝ)) ≤ b)
    (hs : (Γ.card : ℝ) < Real.exp (z * L)) :
    ∃ S x t, t ≤ L ∧ P S x t ∧ ∀ T ∈ Γ, alive S x T → (free S T).card ≤ b := by
  let valid := fun S => ∃ x t, t ≤ L ∧ P S x t ∧
    ((long Γ b S x).card : ℝ) < Real.exp (z * ((L : ℝ) - t))
  let U := univ.filter valid
  have init : ∅ ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _, _, 0, Nat.zero_le _, h0, ?_⟩
    rw [Nat.cast_zero, sub_zero]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hs
  obtain ⟨S, hS, hmax⟩ := U.exists_max_image card ⟨∅, init⟩
  obtain ⟨x, t, ht, hp, hcount⟩ := (mem_filter.mp hS).2
  refine ⟨S, x, t, ht, hp, ?_⟩
  intro T hT ha
  by_contra! hf
  have hB : (long Γ b S x).Nonempty := ⟨T, mem_filter.mpr ⟨hT, ha, hf⟩⟩
  have ht' : t < L := by
    refine ht.lt_of_ne fun he => ?_
    rw [he, sub_self, mul_zero, Real.exp_zero] at hcount
    have hpos : 1 ≤ (long Γ b S x).card := card_pos.mpr hB
    exact hcount.not_ge (by exact_mod_cast hpos)
  obtain ⟨i, hi, c, hc⟩ := frequent _ S hB (fun _ h => (mem_filter.mp h).2.2) hz hd
  have ext : valid (insert i S) := by
    rcases step S x t hp ht' i hi c with h | h
    · exact ⟨_, t, ht, h,
        lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (long_subset Γ b x hi c))) hcount⟩
    refine ⟨_, t+1, ht', h, ?_⟩
    calc
      _ < (1-z) * (long Γ b S x).card := long_drop Γ b x hi c hc
      _ ≤ (1-z) * Real.exp (z * ((L : ℝ) - t)) :=
        mul_le_mul_of_nonneg_left hcount.le (sub_nonneg.mpr hsmall)
      _ ≤ Real.exp (-z) * Real.exp (z * ((L : ℝ) - t)) :=
        mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
  have hm := hmax (insert i S) (mem_filter.mpr ⟨mem_univ _, ext⟩)
  rw [card_insert_of_notMem hi] at hm
  omega

end Ramsey.Sparse
