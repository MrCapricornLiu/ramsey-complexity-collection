module
public import Ramsey.CorePartition.Domination
public import Ramsey.CorePartition.Uniform

/-! # Returning to uniform subdomains after a bounded change of initial law -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V G : Type} [Fintype I] [Fintype V] {A : Table I V} {D : I → I → ℝ}
  {p : I → V → ℝ} {d : I → ℝ} {ν ν' : ℝ}

theorem Stable.mono (h : Stable ν p A d D) (hν : ν ≤ ν') : Stable ν' p A d D :=
  ⟨h.cost.trans (mul_le_mul_of_nonneg_right hν (sq_nonneg _)),
    h.rows.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hν (sq_nonneg _)))⟩

theorem Prepared.change [Fintype G] {M : ℕ} {a : ℝ} {g : I → G} {E : G → G → Prop}
    {p' : I → V → ℝ} (h : Prepared ν M A a p g E D) (hν : ν ≤ ν')
    (h' : mixedC4 p' (rest A D (reserved g E)) ≤ ν') :
    Prepared ν' M A a p' g E D := by
  have hb := mul_le_mul_of_nonneg_right hν (sq_nonneg (Fintype.card I:ℝ))
  exact ⟨h.groups,h.irreflexive,h.symmetric,h.model,h.bound,
    h.cost.trans (add_le_add le_rfl hb),fun S => (h.reserve S).trans hb,
    fun S => (h.pay S).trans hb,h'⟩

omit [Fintype I] in
theorem edge_kernel {g : I → G} {E : G → G → Prop}
    (hd : ∀ a, ¬ E a a) (hs : ∀ a b, E a b ↔ E b a) : Kernel (reserved g E) := by
  refine ⟨fun i => ?_,fun i j => ?_,reserved_nonneg g E⟩
  · simp [reserved,flag,hd]
  rw [reserved,reserved,hs (g i) (g j)]

variable {q : ℕ} {w : I → Fin q → ℝ}

omit [Fintype I] in
theorem bias_upper (hb : ∀ i v, w i v ≤ 2*(1/(q:ℝ))) (i : I) (S : Finset (Fin q)) :
    ∑ u ∈ S, w i u ≤ S.card * (2 * (1/(q:ℝ))) := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=S) (fun u _ => hb i u)

omit [Fintype I] in
theorem bias_atom (hq : 0 < q)
    (hb : ∀ i v, 1/(q:ℝ)/2 ≤ w i v ∧ w i v ≤ 2*(1/(q:ℝ)))
    (T : I → Finset (Fin q)) (i : I) (v : Fin q) :
    flat T i v ≤ 4 * restrict w T i v := by
  have hp (u : Fin q) : 0 < w i u := lt_of_lt_of_le (by positivity) (hb i u).1
  by_cases hv : v ∈ T i
  · have hm : 0 < ∑ u ∈ T i, w i u := (hp v).trans_le
      (single_le_sum (fun u _ => (hp u).le) hv)
    have hn : 0 < ((T i).card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨v,hv⟩)
    have hs := bias_upper (fun j u => (hb j u).2) i (T i)
    simp only [flat,restrict,ite_eq_left hv]
    rw [← mul_div_assoc,div_le_div_iff₀ hn hm,one_mul,mul_comm _ ((T i).card:ℝ)]
    exact hs.trans (mul_le_mul_of_nonneg_left (by linarith only [(hb i v).1]) hn.le)
  simp [flat,restrict,hv]

omit [Fintype I] in
theorem bias_size {m : ℕ} (hm : 0 < m) (hq : 0 < q) (hb : ∀ i v, w i v ≤ 2*(1/(q:ℝ)))
    (i : I) (S : Finset (Fin q))
    (h : 9/((3*m:ℕ):ℝ)^2 ≤ ∑ u ∈ S, w i u) : q ≤ 2*m^2 * S.card := by
  have he := h.trans (bias_upper hb i S)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,mul_one,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at he
  have h' : (q:ℝ) ≤ 2*(m:ℝ)^2 * S.card := by linarith only [he]
  exact_mod_cast h'

theorem bias_cycles (hq : 0 < q)
    (hb : ∀ i v, 1/(q:ℝ)/2 ≤ w i v ∧ w i v ≤ 2*(1/(q:ℝ)))
    (T : I → Finset (Fin q)) {B : Table I (Fin q)} (hs : ∀ i j u v, B i j u v = B j i v u) :
    mixedC4 (flat T) B ≤ 256 * mixedC4 (restrict w T) B := by
  have hn (i : I) (v : Fin q) : 0 ≤ w i v := le_trans (by positivity) (hb i v).1
  have hr (i : I) (v : Fin q) : 0 ≤ restrict w T i v := by
    unfold restrict
    split_ifs
    · exact div_nonneg (hn i v) (sum_nonneg fun u _ => hn i u)
    exact le_rfl
  have hf (i : I) (v : Fin q) : 0 ≤ flat T i v := by unfold flat; split_ifs <;> positivity
  simpa only [show (4:ℝ)^4 = 256 by norm_num] using
    domination hf hr (by norm_num : (0:ℝ) ≤ 4) (bias_atom hq hb T) hs

end Ramsey.CorePartition
