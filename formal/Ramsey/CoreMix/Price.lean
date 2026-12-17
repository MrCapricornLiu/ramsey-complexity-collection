module
public import Ramsey.CoreMix.Discard
public import Ramsey.CoreCost.Small
public import Ramsey.CoreCost.Large
public import Ramsey.CoreFlow.Safe
public import Ramsey.ReserveJanson.Bridge

/-! # The projection estimates after keeping the good half -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix
open ReserveJanson (Distribution)
open CoreLocal

variable {I V : Type} [Fintype I] [Fintype V]

variable {W B U : Table I V} {p : I → V → ℝ}
  {J P F : I → I → ℝ} {x z : I → V} {w : (I → V) → ℝ} {π : I → ℕ}
  {S : Finset I} {i : I} {m a k C D η Z : ℝ} {s : ℕ}
local notation "n" => Fintype.card I

variable {b : Budget} {t : Test} {R Y : ℝ}

theorem price_short (r : Ready b W B U p J P F π)
    (hd : Data p W B w (b.coeff n))
    (h : ∀ z, w z ≠ 0 → passed b W B p J π z)
    (hm : ∀ z, w z ≠ 0 → ∀ i, load (sample B z) (before π univ i) i ≤ b.L)
    (hs : S.card ≤ b.s) (y : I → V) :
    cylinder w S y ≤ 3 * 2^(S.card.choose 2) * ∏ i ∈ S, p i (y i) := by
  have d := r.scales
  have hc := Test.lower d.short d.cuts.1 n
  have hp : 0 ≤ ∏ i ∈ S, p i (y i) := prod_nonneg fun _ _ => hd.init _ _
  apply le_trans (CoreCost.small I V p W B w _ b.short.cutoff _ hd (zero_le_one.trans hc)
    S y π r.inj.injOn (fun z _ i j => (r.weights.bounds i j (z i) (z j)).2.1)
    (fun z hz i hi => ⟨Passed.short (h z hz) hs hi,
      short_room r.weights z (hm z hz i) hs d.room⟩))
  have h₁ := pow_le_pow_right₀ hc (card_le_univ Sᶜ)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hd.coeff).trans d.first
  rw [ReserveJanson.pow_choose]
  linarith only [mul_le_mul_of_nonneg_right h₂
    (mul_nonneg hp (by positivity : 0 ≤ (2:ℝ)^(((S.card:ℝ)*(S.card-1))/2)))]

theorem price_long (r : Ready b W B U p J P F π)
    (hd : Data p W B w (b.coeff n))
    (h : ∀ z, w z ≠ 0 → passed b W B p J π z)
    (hs : b.s < S.card) (y : I → V) :
    cylinder w S y * (2:ℝ)^mass F S ≤ b.T := by
  have d := r.scales
  have hc := Test.lower d.long d.cuts.1 n
  have hd' := hd.coeff
  have hh := d.active.2
  have hf (A : Finset I) : |mass F A - mass P A| ≤ b.error n := by
    apply le_trans (r.reserved A)
    unfold Budget.error
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d.delta.le) (sq_nonneg _)
  apply le_trans (CoreCost.large I V p W B w _ b.all.cutoff _ hd (zero_le_one.trans hc)
    F P b.z (b.error n) d.power.1 d.power.2 r.cap hf
    (fun z hz => Passed.uniform (h z hz) r.cost)
    (fun z hz _ _ hi => Passed.long (h z hz) hi) S y)
  apply le_trans _ (d.last S.card hs (card_le_univ S))
  have hp : 0 ≤ ∏ i ∈ S, p i (y i) := prod_nonneg fun _ _ => hd.init _ _
  have hq : (∏ i ∈ S, p i (y i)) ≤ b.H^S.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hd.init _ _) fun i _ => (r.prob i).atom _
  unfold Budget.tailCost
  have hc' := zero_le_one.trans hc
  have hs' := card_le_univ Sᶜ
  gcongr

end Ramsey.CoreMix
