module
public import Ramsey.CorePartition.GoodSeeds
public import Ramsey.CorePartition.Masks
public import Ramsey.ReserveJanson.Seeds

/-! # The seed layout with prescribed sizes, pair spread and cycle estimates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

open ReserveJanson (Index Token Placement)

variable {k q L : ℕ} {K : Fin k → Finset (Index k)} {T : Fin k → Finset (Fin q)}

theorem paired_count {C : Fin k → Fin q → Token k L}
    {U : Token k L → Fin k → Finset (Fin q)}
    (hp : ∀ z i, ∀ v ∈ U z i, ∀ j ∈ K i, z j = C i v j)
    (a : Index k) (hd : Disjoint (K a.1) (K a.2)) (u v : Fin q) :
    L ^ ((K a.1).card + (K a.2).card) *
      (univ.filter (fun z => u ∈ U z a.1 ∧ v ∈ U z a.2)).card ≤ Fintype.card (Token k L) := by
  rw [← card_union_of_disjoint hd]
  apply ReserveJanson.fibre_count
  intro z hz t ht j hj
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hz).2
  obtain ⟨h₁',h₂'⟩ := (mem_filter.mp ht).2
  rcases mem_union.mp hj with h | h
  · exact (hp z _ _ h₁ j h).trans (hp t _ _ h₁' j h).symm
  exact (hp z _ _ h₂ j h).trans (hp t _ _ h₂' j h).symm

theorem atoms {U : Fin k → Finset (Fin q)}
    (h : ∀ i, (U i).card = width T K L i) (S : Finset (Fin k)) (x : Fin k → Fin q) :
    (∏ i ∈ S, flat U i (x i)) ≤ ∏ i ∈ S, 1 / (width T K L i : ℝ) := by
  apply prod_le_prod₀
  · intro i _
    unfold flat
    split_ifs <;> positivity
  intro i _
  rw [flat,h i]
  split_ifs
  · exact le_rfl
  positivity

theorem seed : SeedGoal := by
  intro k q L M G V _ e g E T B ν hk hL hG hM he hd hs hT hsymm hb hc
  obtain ⟨K,hK,hdis,hcom⟩ := masks hG hM g hd hs
  have hsize (i : Fin k) : L ^ (K i).card ≤ (T i).card :=
    (Nat.pow_le_pow_right hL (hK i)).trans (hT i)
  have hfit (i : Fin k) : L ^ (K i).card ≤ q :=
    (hsize i).trans ((card_le_univ (T i)).trans_eq (Fintype.card_fin _))
  have ht (i : Fin k) : (T i).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by positivity) (hT i))
  have hw (i : Fin k) : 0 < width T K L i := Nat.div_pos (hsize i) (by positivity)
  obtain ⟨a⟩ := arrange T K L
  obtain ⟨σ,Z,hZ,hc'⟩ := good_seeds a hk hL ht hw hsymm hb hc
  let A (i : Fin k) := active (locate a i (σ i))
  let C (i : Fin k) := letter hL (locate a i (σ i))
  let U := domains a σ
  have hp : Placement e (retained g E) K A C :=
    ⟨he,fun _ h => (mem_retained.mp h).1,hfit,fun i => balanced hL (locate a i (σ i)),hcom⟩
  have hpin (z : Token k L) (i : Fin k) (v : Fin q) (hv : v ∈ U z i) :
      A i v ∧ ∀ j ∈ K i, z j = C i v j := subdomain_pins a hL i (σ i) z v hv
  have hu (z : Token k L) (i : Fin k) : (U z i).card = width T K L i :=
    subdomain_card a i (σ i) z
  refine ⟨K,A,C,Z,U,⟨hp,hL,hZ,hdis,hK,hw,hu,
    fun z i => subdomain_subset a i (σ i) z,hpin,?_,fun z => atoms (hu z)⟩,hc'⟩
  intro p h
  exact paired_count (U:=U) (C:=C) (fun z i v hv => (hpin z i v hv).2) p (hdis p h)

end Ramsey.CorePartition
