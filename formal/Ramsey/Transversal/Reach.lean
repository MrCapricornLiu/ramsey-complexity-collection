module
public import Ramsey.Transversal.Margins

/-! # Iteration of the exceptional-label construction -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Layer

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d R : ℕ}
  {c ε δ t σ a A : ℝ}

def Reach (c ε δ : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ A : ℝ, 0 < A ∧
    ∀ (V : Type) [Fintype V] [Nonempty V], Big ε (Fintype.card V) →
    ∃ (I : Type) (_inst : Fintype I) (_ : Nonempty I)
        (H : I → I → V → V → Prop) (B : Finset V),
      2 * bits (Fintype.card V) ≤ Fintype.card I ∧ Fintype.card I ≤ A * bits (Fintype.card V) ∧
      Oriented H ∧ Outgoing H c ε ∧ δ ≤ share B ∧ Rare H B σ

lemma new_size (R : ℕ) {m : ℝ} (h : (Fintype.card I:ℝ) ≤ A*m) :
    (Fintype.card (I ⊕ New I R):ℝ) ≤ (1+R)*A*m := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
  rw [mul_assoc,add_mul,one_mul]
  gcongr

namespace Margin
variable (M : Margin a c ε)
include M

lemma start : Reach c ε 0 := by
  intro σ hs
  refine ⟨3,by norm_num,?_⟩
  intro V _ _ hb
  let k := ⌈2 * bits (Fintype.card V)⌉₊
  have hm := hb.many
  have hk : 2 * bits (Fintype.card V) ≤ (k:ℝ) := Nat.le_ceil _
  have hk0 : (0:ℝ) < k := by linarith
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by exact_mod_cast hk0)
  refine ⟨Fin k,inferInstance,hne,(fun _ _ _ _ => False),∅,by simpa using hk,?_,
    fun _ _ _ _ hx => hx.elim,?_,(share_range _).1,?_⟩
  · rw [Fintype.card_fin]
    exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  · intro _
    simp [empty_density]
    exact ⟨mul_nonneg M.budget (by linarith),by linarith⟩
  intro x _
  simp only [hits,notMem_empty,filter_false,card_empty,Nat.cast_zero]
  positivity

lemma promotion (hδ : 0 ≤ δ) (hδ' : δ ≤ a) (ht : 0 ≤ t) (ht' : t ≤ a)
    (hstep : t ≤ δ + ε) (reach : Reach c ε δ) : Reach c ε t := by
  intro σ hs
  have he := M.step
  obtain ⟨R,hR⟩ := factor (mul_pos hs he)
  obtain ⟨A,hA,h⟩ := reach (σ*ε/8) (by positivity)
  refine ⟨(1+R)*A,by positivity,?_⟩
  intro V _ _ hb
  have hm : 0 < bits (Fintype.card V) := by linarith [hb.many]
  obtain ⟨I,fi,ni,H,B,hk,hk',ho,hc,hB,hr⟩ := h V hb
  obtain ⟨C,hC,hC'⟩ := names hb ht (ht'.trans M.le)
  obtain ⟨d,hd,hu,hs'⟩ := M.degree hb zero_lt_one le_rfl
  obtain ⟨P,hp⟩ := regular (I := I) (d := d) R (by exact_mod_cast hu.trans hk)
  refine ⟨I ⊕ New I R,inferInstance,inferInstance,extend H P B C,C,?_,new_size R hk',
    oriented ho, outgoing hc hp hu (M.cost hm.le hs' ?_),hC,
    propagate hm hk hp he (by linarith [M.small]) hs hR hd hu hr⟩
  · rw [Fintype.card_sum,Nat.cast_add]
    exact hk.trans (le_add_of_nonneg_right (by positivity))
  rw [one_mul]
  have hu' := sub_nonneg.mpr (share_range B).2
  have hv := mul_le_mul (show share C ≤ δ+2*ε by linarith only [hC',hstep])
    (sub_le_sub_left hB 1) hu' (by positivity)
  linarith only [hv,M.parabola hδ hδ',mul_nonneg he.le hδ]

lemma advance (i : ℕ) : Reach c ε (min (i*ε) a) := by
  have he := M.step
  have ha := M.pos
  induction i with
  | zero => simpa [min_eq_left ha.le] using M.start
  | succ i ih =>
    refine M.promotion (le_min (by positivity) ha.le) (min_le_right _ _)
      (le_min (by positivity) ha.le) (min_le_right _ _) ?_ ih
    rcases le_total ((i:ℝ)*ε) a with h|h
    · rw [min_eq_left h]
      apply (min_le_left _ _).trans
      rw [Nat.cast_succ,add_mul,one_mul]
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right he.le)

lemma reach : Reach c ε a := by
  have h : a ≤ (⌈a/ε⌉₊:ℝ)*ε := (div_le_iff₀ M.step).mp (Nat.le_ceil _)
  simpa only [min_eq_right h] using M.advance ⌈a/ε⌉₊

end Margin

end Layer
end Ramsey.Transversal
