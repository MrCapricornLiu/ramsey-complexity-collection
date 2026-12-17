module
public import Ramsey.Transversal.Rectangle

/-! # Forcing a small fraction of exceptional labels -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Layer

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d R : ℕ}
  {c ε δ t σ a A : ℝ}

section Arithmetic
variable {m k z b r l : ℝ}

lemma ratio (hm : 0 < m) (hk : 2*m ≤ k) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hl : (1+ε)*m ≤ l) (hu : l ≤ 2*m) (he : 0 < ε) (he1 : ε ≤ 1)
    (hr : 0 ≤ r) (hs : 0 < σ) (hR : 8 ≤ σ*ε*r)
    (hprev : z ≤ σ*ε/8*k)
    (hnext : l*b - r*l*z ≤ (k+b)*m + m^2) :
    k+b ≤ σ*(k+r*k) := by
  have hk0 : 0 < k := by linarith only [hm,hk]
  have hlow := mul_le_mul_of_nonneg_right hl hb
  have hhigh := mul_le_mul_of_nonneg_left (mul_le_mul hu hprev hz (by positivity)) hr
  have hslack := mul_le_mul_of_nonneg_right hR (show 0 ≤ k*m by positivity)
  have hsquare := mul_le_mul_of_nonneg_right hk hm.le
  have hex := mul_le_mul_of_nonneg_right he1 (show 0 ≤ k*m by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ε*m by positivity)
  linarith only [hlow,hhigh,hslack,hsquare,hex,hnext,mul_pos hm hk0,
    show 0 < ε*m*(σ*k) by positivity]

lemma last (hm : 0 < m) (hk : 2*m ≤ k) (hz : 0 ≤ z) (ha : a ≤ 1)
    (hl : (a+ε)*m ≤ l) (hu : l ≤ 2*m) (hr : 0 ≤ r) (hR : 8 ≤ ε*r)
    (hprev : z ≤ ε/8*k) :
    a*(k+r*k)*m + m^2 < l*(r*k) - r*l*z := by
  have hk0 : 0 < k := by linarith only [hm,hk]
  have hlow := mul_le_mul_of_nonneg_right hl (show 0 ≤ r*k by positivity)
  have hhigh := mul_le_mul_of_nonneg_left (mul_le_mul hu hprev hz (by positivity)) hr
  have hslack := mul_le_mul_of_nonneg_right hR (show 0 ≤ k*m by positivity)
  have hsquare := mul_le_mul_of_nonneg_right hk hm.le
  have hex := mul_le_mul_of_nonneg_right ha (show 0 ≤ k*m by positivity)
  linarith only [hlow,hhigh,hslack,hsquare,hex,mul_pos hm hk0]

end Arithmetic

variable {P : New I R → Finset I} {H : I → I → V → V → Prop} {B C : Finset V}

def Rare (H : I → I → V → V → Prop) (B : Finset V) (σ : ℝ) : Prop :=
  ∀ x, mild H x → ((hits B x).card:ℝ) ≤ σ * Fintype.card I

omit [Fintype V] in
lemma book (x : I ⊕ J → V) (C : Finset V) :
    ((hits C x).card:ℝ) ≤ Fintype.card I + ((hits C (x ∘ Sum.inr)).card:ℝ) := by
  rw [← hits_sum,Fintype.sum_sum_type]
  have h : ((hits C (x ∘ Sum.inl)).card:ℝ) ≤ Fintype.card I := by
    exact_mod_cast (hits C (x ∘ Sum.inl)).card_le_univ
  rw [← hits_sum] at h
  rw [← hits_sum]
  exact add_le_add h le_rfl

lemma propagate (hm : 0 < bits (Fintype.card V)) (hk : 2*bits (Fintype.card V) ≤ Fintype.card I)
    (hp : Regular P d R) (he : 0 < ε) (he1 : ε ≤ 1) (hs : 0 < σ) (hR : 8 ≤ σ*ε*R)
    (hd : (1+ε)*bits (Fintype.card V) ≤ d) (hu : d ≤ 2*bits (Fintype.card V))
    (hr : Rare H B (σ*ε/8)) :
    Rare (extend H P B C) C σ := by
  intro x hx
  let T := hits C (x ∘ Sum.inr)
  have h₁ := cross (B := B) (H := H) hp x T (C := C) (fun _ h => (mem_filter.mp h).2)
  have h₂ := h₁.trans (hx _)
  rw [card_disjSum,card_univ,Nat.cast_add] at h₂
  apply (book x C).trans
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
  exact ratio hm hk (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd hu he he1
    (by positivity) hs hR (hr _ (old hx)) h₂

lemma finish (hm : 0 < bits (Fintype.card V)) (hk : 2*bits (Fintype.card V) ≤ Fintype.card I)
    (hp : Regular P d R) (ha : a ≤ 1) (hR : 8 ≤ ε*R)
    (hd : (a+ε)*bits (Fintype.card V) ≤ d) (hu : d ≤ 2*bits (Fintype.card V))
    (hr : Rare H B (ε/8))
    (hn : (Fintype.card (I ⊕ New I R):ℝ) + bits (Fintype.card V) ≤ bits (Fintype.card V)^2) :
    Expensive (extend H P B univ) a := by
  intro x hx
  have hx' : mild (extend H P B univ) x := by
    intro S
    exact (hx S).trans (by rw [add_assoc]; exact add_le_add le_rfl hn)
  have h₁ := cross (B := B) (H := H) hp x univ (C := univ) (fun _ _ => mem_univ _)
  rw [univ_disjSum_univ,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h₁
  rw [add_assoc]
  apply lt_of_le_of_lt (add_le_add le_rfl hn)
  apply lt_of_lt_of_le _ h₁
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
  exact last hm hk (Nat.cast_nonneg _) ha hd hu (by positivity) hR (hr _ (old hx'))

end Layer
end Ramsey.Transversal
