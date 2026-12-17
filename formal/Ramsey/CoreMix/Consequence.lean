module
public import Ramsey.CoreMix.Localize
public import Ramsey.CoreMix.Typical
public import Ramsey.ReserveJanson.Sparse

/-! # Uniform lower bound for one selector and localization on the same graph law -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Index Token Tuple Forbidden bucketSize bucketRates bucketCost Opposite Covers)
variable {m L M : ℕ} {d a ε : ℝ} {f : Front} {V : Type}
local notation "q" => bucketSize m
local notation "slots" => (3*m)
variable {graph : BitsGraph V}
  {R : Forbidden (3*m) V} {e : Fin (3*m) → Fin (bucketSize m) → V}
  {A : Table (Fin (3*m)) (Fin (bucketSize m))} {c : Bool}
  {p : Fin (3*m) → Fin (bucketSize m) → ℝ}

theorem compare_failure {X : Type} [Fintype X] (P Q : X → Prop) (h : ∀ x, P x → ¬ Q x) :
    (𝔼 x, flag (Q x)) ≤ 𝔼 x, flag (¬ P x) := by
  apply expect_le_expect
  intro x _
  by_cases hp : P x
  · simp [flag,hp,h x hp]
  by_cases hq : Q x <;> norm_num [flag,hp,hq]

theorem thin_general (ht : TypicalGoal) :
    ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2^m →
      (𝔼 g : BitsGraph V, flag (ReserveJanson.Thin m ε (edge g))) ≤ η := by
  intro ε he he' η hη
  have hd : 0 < ε/4 := by positivity
  filter_upwards [ht (ε/4) hd (by linarith) η hη,ReserveJanson.sparse he,
    ReserveJanson.bucket_size] with m h hs hb
  obtain ⟨L,M,f,a,r,hp,hg⟩ := h
  intro V _ _ hV
  apply le_trans _ (hg V hV)
  apply compare_failure
  rintro g hu ⟨c,R,hr,hv,hcost⟩
  obtain ⟨e,hin,h'⟩ := hs hV hb.1 hb.2.1 hcost
  have hz := (cost_excludes r hu hp hr hv hin).resolve_right hd.not_ge
  linarith only [hz,h']

theorem thin_of (ht : TypicalGoal) : ReserveJanson.ThinGoal := by
  intro ε he he' η hη
  filter_upwards [thin_general ht ε he he' η hη] with m hm
  exact hm _ (by simp)

theorem local_of (ht : TypicalGoal) : ReserveJanson.LocalGoal := by
  intro ε he he'
  obtain ⟨d,α,hd,hd',hα,h₁,h₂⟩ := precision he he'
  refine ⟨d,hd,?_⟩
  intro η hη
  filter_upwards [ht d hd (by linarith) η hη] with m h
  obtain ⟨L,M,f,a,r,hp,hg⟩ := h
  apply le_trans _ (hg (Fin m → Bool) (by simp))
  exact compare_failure _ _ (fun _ hu hn => hn (locate r hu hp hd hd' he he' hα h₁ h₂))

end Ramsey.CoreMix
