module
public import Ramsey.Transversal.TotalGoal
public import Ramsey.Transversal.State

/-! # Keeping the largest atom small along an arbitrary prefix -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Trim

variable {I V : Type} [Fintype I] [Fintype V] {m r t K : ℕ} {δ ρ u : ℝ}
  {D : I → I → V → V → Prop} {w : I → V → ℝ} {S : Finset I} {i : I}

/-- Joint cost control by the cap rather than an entropy inequality. -/
structure Setup (D : I → I → V → V → Prop) (K r t : ℕ) (ρ δ u : ℝ) : Prop where
  v : Fintype.card V = 2^(r+t+1)
  kpos : 1 ≤ K
  order : K ≤ 2^r
  pos : 0 < ρ
  strict : 0 < δ
  accurate : 32*(Fintype.card I:ℝ)^2*δ < ρ
  slack : t*ρ ≤ u
  small : u ≤ 1/4
  sym : ∀ i j x y, D i j x y ↔ D j i y x
  fill : ∀ i j, i ≠ j → CanFill (D i j) K δ

def cap (S : Finset I) (V : Type) [Fintype V] := (2:ℝ)^(erased S) / Fintype.card V

structure State (D : I → I → V → V → Prop) (S : Finset I) (w : I → V → ℝ) (ρ : ℝ) :
    Prop where
  box : ∀ i ∈ S, within (cap S V) (w i)
  size : ∀ i ∈ S, |mass (w i)-1| ≤ erased S * ρ
  both : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    pair (D i j) (w i) (w j) ≤ density (D i j) + erased S * ρ
  complete : ∀ x, Active D S w x → ∃ y, Solution D y

namespace Setup
variable (Q : Setup D K r t ρ δ u)
include Q

lemma cards : 1 < Fintype.card V := by
  rw [Q.v]
  exact one_lt_pow₀ (by decide) (by omega)

lemma initial : State D univ (startWeights I V) ρ := by
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Nat.zero_lt_of_lt Q.cards
  have he : erased (univ : Finset I) = 0 := by simp [erased]
  constructor
  · intro i _ x
    simp only [startWeights,cap,he,pow_zero]
    exact ⟨by positivity,le_rfl⟩
  · intro i _
    simp [mass,startWeights,he,hn.ne']
  · intro i _ j _ _
    simp [start_pair,he]
  · exact fun x h => ⟨x,fun i j hij => h.2 i (mem_univ _) j (mem_univ _) hij⟩

lemma amount (h : State D S w ρ) (ht : erased S ≤ t) (hi : i ∈ S) :
    1-u ≤ mass (w i) ∧ 1/2 ≤ mass (w i) ∧ mass (w i) ≤ 2 := by
  have he := (h.size i hi).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ht) Q.pos.le).trans Q.slack)
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact ⟨by linarith,by linarith [Q.small],by linarith [Q.small]⟩

lemma limited (ht : erased S ≤ t) :
    cap S V * ((2:ℝ)^r) ≤ 1/2 := by
  unfold cap
  rw [Q.v,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_mul_div,← pow_add,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma dist (h : State D S w ρ) (ht : erased S ≤ t) (hi : i ∈ S)
    {L : ℕ} (hl : 0 < L) (hL : L ≤ 2^r) : Dist L (normalize (w i)) := by
  have hm := (Q.amount h ht hi).2.1
  have hp : 0 < mass (w i) := by linarith
  constructor
  · unfold normalize
    rw [← sum_div]
    exact div_self hp.ne'
  intro x
  obtain ⟨h₁,h₂⟩ := h.box i hi x
  refine ⟨div_nonneg h₁ hp.le, (div_le_div_iff₀ hp (by positivity)).mpr ?_⟩
  rw [one_mul]
  have hR : (L:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast hL
  exact (mul_le_mul h₂ hR (by positivity) (h₁.trans h₂)).trans ((Q.limited ht).trans hm)

lemma local_dist (h : State D S w ρ) (ht : erased S ≤ t) (hi : i ∈ S) :
    Dist K (normalize (w i)) := Q.dist h ht hi Q.kpos Q.order

lemma smooth (h : State D S w ρ) (ht : erased S ≤ t) (hi : i ∈ S) :
    Mass.Box (fun y => Transversal.smooth (Fintype.card V) (w i y)) 2 := by
  intro y
  have hn : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast Q.cards
  have hl : 0 < log (Fintype.card V) := log_pos (by linarith)
  have hc : cap S V ≤ 1 := (le_mul_of_one_le_right
    (show 0 ≤ cap S V by unfold cap; positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r))).trans
      ((Q.limited ht).trans (by norm_num))
  obtain ⟨h₁,h₂⟩ := h.box i hi y
  have hh : 1+Fintype.card V*w i y ≤ (Fintype.card V:ℝ)^2 :=
    by nlinarith [h₂.trans hc]
  unfold Transversal.smooth
  refine ⟨div_nonneg (log_nonneg (by nlinarith)) hl.le,(div_le_iff₀ hl).mpr ?_⟩
  simpa using (log_le_log (by nlinarith) hh).trans (log_pow _ _).le

end Setup

end Trim
end Ramsey.Transversal
