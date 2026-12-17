module
public import Ramsey.CorePartition.Shuffle

/-! # One common ordering per position works for at least half the seeds -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

open ReserveJanson (Index Token Placement)

theorem half {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ} {a : ℝ}
    (ha : 0 < a) (hf : ∀ x, 0 ≤ f x) (h : (𝔼 x, f x) ≤ a) :
    ∃ Z : Finset X, Fintype.card X ≤ 2 * Z.card ∧ ∀ x ∈ Z, f x ≤ 2*a := by
  let Z := univ.filter (fun x => f x ≤ 2*a)
  refine ⟨Z,?_,fun x hx => (mem_filter.mp hx).2⟩
  have hsum : (∑ x, f x) ≤ a * Fintype.card X := by
    rwa [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at h
  have htail : (Zᶜ.card:ℝ) * (2*a) ≤ ∑ x, f x := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x))
    intro x hx
    have hn := mem_compl.mp hx
    exact le_of_not_ge (fun ht => hn (mem_filter.mpr ⟨mem_univ _,ht⟩))
  have ht : 2 * (Zᶜ.card:ℝ) ≤ Fintype.card X := by
    exact le_of_mul_le_mul_left (by linarith only [htail,hsum]) ha
  have ht' : 2 * Zᶜ.card ≤ Fintype.card X := by exact_mod_cast ht
  have := card_compl_add_card Z
  omega

variable {k q L : ℕ} {K : Fin k → Finset (Index k)} {T : Fin k → Finset (Fin q)}
  {B : Table (Fin k) (Fin q)} {ν : ℝ}

theorem permuted_mean (a : Arrangement T K L) (hk : 0 < k)
    (ht : ∀ i, (T i).Nonempty) (h : ∀ i, 0 < width T K L i)
    (hb : ∀ i j u v, |B i j u v| ≤ 1) (hc : mixedC4 (flat T) B ≤ ν)
    (z : Token k L) :
    independent (fun _ : Fin k => CoreLocal.uniform (Shuffle T))
      (fun σ => mixedC4 (flat (domains a σ z)) B) ≤ ν + 12 / (k:ℝ) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hP : ProductLaw (fun _ : Fin k => CoreLocal.uniform (Shuffle T)) :=
    ⟨fun _ => uniform_mass, fun _ => uniform_nonneg⟩
  have hr (σ : Fin k → Shuffle T) : ProductLaw (fun i => row a z i (σ i)) :=
    flat_law (domains_nonempty a h σ z)
  have h' := random_law (row a z) (flat_law ht) hP hr (row_average a h z) hb
  rw [Fintype.card_fin] at h'
  exact h'.trans (add_le_add hc le_rfl)

theorem good_seeds (a : Arrangement T K L) (hk : 0 < k) (hL : 0 < L)
    (ht : ∀ i, (T i).Nonempty) (h : ∀ i, 0 < width T K L i)
    (hs : ∀ i j u v, B i j u v = B j i v u)
    (hb : ∀ i j u v, |B i j u v| ≤ 1) (hc : mixedC4 (flat T) B ≤ ν) :
    ∃ (σ : Fin k → Shuffle T) (Z : Finset (Token k L)),
      Fintype.card (Token k L) ≤ 2 * Z.card ∧
      ∀ z ∈ Z, mixedC4 (flat (domains a σ z)) B ≤ 2 * (ν + 12/(k:ℝ)) := by
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero L := ⟨hL.ne'⟩
  let P := fun _ : Fin k => CoreLocal.uniform (Shuffle T)
  have hP : ProductLaw P := ⟨fun _ => uniform_mass, fun _ => uniform_nonneg⟩
  have hm : independent P (fun σ => 𝔼 z : Token k L, mixedC4 (flat (domains a σ z)) B) ≤
      ν + 12/(k:ℝ) := by
    rw [independent_expect]
    exact expect_le univ_nonempty (fun z _ => permuted_mean a hk ht h hb hc z)
  obtain ⟨σ,hσ⟩ := pick hP hm
  have hν := (mixedC4_nonneg (flat_law ht) hs).trans hc
  exact ⟨σ,half (by positivity) (fun z => mixedC4_nonneg
    (flat_law (domains_nonempty a h σ z)) hs) hσ⟩

end Ramsey.CorePartition
