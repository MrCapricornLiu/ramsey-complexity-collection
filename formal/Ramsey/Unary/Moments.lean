module
public import Ramsey.Unary.Joint
public import Ramsey.Unary.Intersect

/-! # Clique counts, pair counts, and the exact variance comparison -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.Unary.Pairs

variable {V : Type} [Fintype V] [LinearOrder V] {q h : ℕ}

def mean (n h : ℕ) := (n.choose h:ℝ) * base h

def Z (h : ℕ) (g : Draw V) := ((cliques (graph g) h).card:ℝ)

def D (h q : ℕ) (g : Draw V) := collision (cliques (graph g) h) q

def factor (n h t : ℕ) := ((h:ℝ)^2 / n)^t * (2:ℝ)^(t.choose 2)

def weighted (F : ℕ → ℝ) (Q : Finset (Finset V)) :=
  ∑ A ∈ Q, ∑ B ∈ Q, F (A ∩ B).card

lemma Z_mean (h : ℕ) :
    (𝔼 g : Draw V, Z h g) = mean (Fintype.card V) h := by
  have he (g : Draw V) :
      Z h g = ∑ A ∈ powersetCard h univ, flag (complete (graph g) A) := by
    simp [Z,cliques,flag]
  simp_rw [he]
  rw [expect_sum_comm]
  calc
    _ = ∑ _ ∈ powersetCard h (univ : Finset V), base h :=
      sum_congr rfl fun _ ha => clique_mass (mem_powersetCard.mp ha).2
    _ = _ := by simp [card_powersetCard,mean]

lemma weighted_mean (h : ℕ) (F : ℕ → ℝ) :
    (𝔼 g : Draw V, weighted F (cliques (graph g) h)) =
      weighted (fun t => (base h)^2 * (2:ℝ)^(t.choose 2) * F t)
        (powersetCard h (univ : Finset V)) := by
  let L := powersetCard h (univ : Finset V)
  have he (g : Draw V) :
      weighted F (cliques (graph g) h) = ∑ A ∈ L, ∑ B ∈ L,
        flag (complete (graph g) A) * flag (complete (graph g) B) * F (A ∩ B).card := by
    unfold L weighted cliques
    simp_rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases ha : complete (graph g) A
    · simp [flag,ha,ite_mul]
    · simp [flag,ha]
  simp_rw [he]
  rw [expect_sum_comm]
  refine sum_congr rfl fun A ha => ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun B hb => ?_
  rw [← expect_mul,pair_mass (mem_powersetCard.mp ha).2 (mem_powersetCard.mp hb).2]

lemma D_weighted (h q : ℕ) : D (V := V) h q =
    fun g => weighted (fun t => flag (q ≤ t)) (cliques (graph g) h) := by
  funext g
  unfold D weighted collision
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  congr 5
  exact Subsingleton.elim _ _

lemma variance (h : ℕ) :
    (𝔼 g : Draw V, (Z h g - mean (Fintype.card V) h)^2) ≤
      𝔼 g : Draw V, D h 2 g := by
  let μ := mean (Fintype.card V) h
  have hex (g : Draw V) : (Z h g - μ)^2 = (Z h g)^2 - Z h g * (2 * μ) + μ^2 := by ring
  have hm : (𝔼 g : Draw V, (Z h g)^2) ≤ μ^2 + 𝔼 g : Draw V, D h 2 g := by
    let L := powersetCard h (univ : Finset V)
    have hz (g : Draw V) : (Z h g)^2 = weighted (fun _ => 1) (cliques (graph g) h) := by
      simp [Z,weighted,sq]
    have hp : μ^2 = weighted (fun _ => (base h)^2) L := by
      simp [μ,mean,weighted,L,card_powersetCard]
      ring
    simp_rw [hz]
    rw [weighted_mean,hp,D_weighted,weighted_mean]
    unfold weighted
    rw [← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun B _ => ?_
    by_cases hl : 2 ≤ (A ∩ B).card
    · simp [flag,hl,sq_nonneg]
    · simp [flag,hl,Nat.choose_eq_zero_of_lt (lt_of_not_ge hl)]
  change (𝔼 g : Draw V, (Z h g - μ)^2) ≤ _
  simp_rw [hex]
  rw [expect_add_distrib,expect_sub_distrib,← expect_mul,Z_mean,Fintype.expect_const]
  unfold μ at *
  linarith

end Ramsey.Unary.Pairs
