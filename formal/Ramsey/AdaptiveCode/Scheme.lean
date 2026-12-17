module
public import Ramsey.AdaptiveCode.SchemeGoal
public import Ramsey.AdaptiveCode.MixedPatterns
public import Ramsey.AdaptiveCode.Exchange
public import Ramsey.AdaptiveCode.Prune
public import Ramsey.AdaptiveCode.Chunk

/-! # A regular trial for every specialization of symbolic row generators

At fixed parameters, prune the columns before looking at the graph. To handle
all specializations simultaneously, query every candidate embedding on both
samples. This finite list requires no model of a rank-dependent search.
-/
@[expose] public section
noncomputable section
open Module MvPolynomial
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {ι T J X I σ : Type} [DecidableEq ι]

private lemma flag_le_of_imp {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [flag, hp, h hp]
  · simp [flag, hp]
    split <;> norm_num

section Single

variable [Fintype ι] [Fintype J] [Fintype X] [Fintype I] [DecidableEq J] [DecidableEq X]
    {q D : ℕ} {L N : ℝ}

/-- With a fixed field and parameter tuple, even arbitrary polynomial entries
can be pruned independently of the graph. -/
theorem fixed_trial (A : I → J → MvPolynomial σ ℤ) (F : Type) [Field F] (z : σ → F)
    (hJ : Fintype.card J = 2 * Fintype.card X)
    (hfit : (Fintype.card I + 1) * Fintype.card I * D ≤ Fintype.card X)
    (hdpos : 1 ≤ D) (hdsize : D ≤ Fintype.card X)
    (hlpos : 1 ≤ L) (hdim : (Fintype.card I : ℝ) ≤ L)
    (hnpos : 1 ≤ N) (hcap : (Fintype.card (ι → X) : ℝ) ≤ N) :
    (𝔼 ω : BitsGraph (ι × J), flag (¬ OK (chunkEdges ω) A X F z q)) ≤
      totalErr (Fintype.card ι) q D L N := by
  let M (i : I) (j : J) := eval₂ (Int.castRingHom F) z (A i j)
  obtain ⟨S, hs, hd⟩ := prune M hJ hfit
  let b : X ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hs])
  let e : X ↪ J := b.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let U := code (fun i x => A i (e x)) F z
  have dim : finrank F U ≤ Fintype.card I :=
    finrank_range_le_card (R := F) (fun i x => M i (e x))
  have ctrl : Controls ι U D L N :=
    ⟨hdpos, hdsize, hd.distance b, hlpos, (Nat.cast_le.mpr dim).trans hdim,
      hnpos, by rw [finrank_pi]; exact hcap⟩
  refine le_trans (Finset.expect_le_expect fun ω _ => flag_le_of_imp ?_) (chunk_detect ctrl e q)
  exact fun hbad hgood => hbad ⟨e, hgood⟩

end Single

/-- The double-sampling lemma allows a class in Type 1, so a field and
its operations can be part of a single witness. -/
private structure SchemePoint (σ : Type) where
  K : Type
  inst : Field K
  z : σ → K

private def trialFailure (A : T → I → J → MvPolynomial σ ℤ) (X : Type) (q : ℕ)
    (p : SchemePoint σ) (t : T) (ω : BitsGraph (ι × J)) : Prop :=
  letI := p.inst
  ¬ OK (chunkEdges ω) (A t) X p.K p.z q

variable [Fintype ι] [Fintype T] [Fintype J] [Fintype X] [Fintype I] [Fintype σ]
    [DecidableEq J] [DecidableEq X]

private theorem trial_pattern_limit (A : T → I → J → MvPolynomial σ ℤ)
    (hA : ∀ t i j, RankEntry (A t i j)) (q : ℕ) :
    PatternLimit (trialFailure (ι := ι) A X q) (2 ^ schemeBudget ι T J X σ) := by
  intro a b
  let G (p : T × Bool × (X ↪ J)) :=
    chunkFamily (chunkEdges (if p.2.1 then b p.1 else a p.1)) p.2.2
  let B (p : T × Bool × (X ↪ J)) (i : I) (x : X) := A p.1 i (p.2.2 x)
  obtain ⟨C, hC, hc⟩ := mixed_patterns_all G B (fun p i x => hA p.1 i (p.2.2 x))
  let miss (r : T × Bool × (X ↪ J) → Finset ι → Prop) (t : T) (s : Bool) :=
    ¬ ∃ e : X ↪ J, ∀ S : Finset ι, S.card ≤ q → r (t, s, e) S
  let decode (r : T × Bool × (X ↪ J) → Finset ι → Prop) (t : T) :=
    (decide (miss r t false), decide (miss r t true))
  have hsize : C.card ≤ 2 ^ schemeBudget ι T J X σ :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hc
  refine ⟨C.image decode, Finset.card_image_le.trans hsize, ?_⟩
  rintro ⟨F, hF, z⟩
  refine Finset.mem_image.mpr ⟨_, hC F z, ?_⟩
  funext t
  apply Prod.ext <;> exact decide_eq_decide.mpr Iff.rfl

/-- The uniform step only needs a pointwise estimate for each trial. -/
theorem scheme_of_fixed_trials [DecidableEq T] (A : T → I → J → MvPolynomial σ ℤ)
    (hA : ∀ t i j, RankEntry (A t i j)) (q : ℕ)
    (h : ∀ (F : Type) [Field F] (z : σ → F) (t : T),
      (𝔼 ω : BitsGraph (ι × J), flag (¬ OK (chunkEdges ω) (A t) X F z q)) ≤ 1/4) :
    (𝔼 ω : T → BitsGraph (ι × J), flag (∃ (F : Type) (_ : Field F) (z : σ → F),
      ∀ t, ¬ OK (chunkEdges (ω t)) (A t) X F z q)) ≤
      2 * (2 : ℝ) ^ schemeBudget ι T J X σ * (1/2 : ℝ) ^ (Fintype.card T / 2) := by
  have hP := trial_pattern_limit (ι := ι) (X := X) A hA q
  have bound := exchange (SchemePoint σ) T (BitsGraph (ι × J)) _ _ hP (by
    rintro ⟨F, hF, z⟩ t
    exact h F z t)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at bound
  rw [Subsingleton.elim (fun a b : T => Classical.propDecidable (a = b) : DecidableEq T)
    (inferInstance : DecidableEq T)] at bound
  refine le_trans (Finset.expect_le_expect fun ω _ => flag_le_of_imp ?_) bound
  rintro ⟨F, hF, z, hz⟩
  exact ⟨⟨F, hF, z⟩, hz⟩

theorem scheme : SchemeGoal := by
  intro ι T J X I σ _ _ _ _ _ _ _ _ _ _ q D L N A hA hJ hfit hdpos hdsize hlpos hdim
    hnpos hcap herr
  apply scheme_of_fixed_trials A hA q
  intro F _ z t
  exact (fixed_trial (A t) F z hJ hfit hdpos hdsize hlpos hdim hnpos hcap).trans herr

end Ramsey.AdaptiveCode
