module
public import Ramsey.Transversal.Reach

/-! # The final counting layer -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Layer

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d R : ℕ}
  {c ε δ t σ a A : ℝ}

end Layer
open Layer Filter

theorem template : TemplateGoal := by
  intro a c ha hk hc
  obtain ⟨ε,M⟩ := margin ha hk hc
  have he := M.step
  obtain ⟨A,hA,h⟩ := M.reach (ε/8) (by positivity)
  obtain ⟨R,hR⟩ := factor he
  let L := (1+R)*A
  refine ⟨ε,L,he,by unfold L; positivity,?_⟩
  filter_upwards [big he L] with n hn
  intro V _ hv
  subst n
  have hb := hn.1
  have hm : 0 < bits (Fintype.card V) := by linarith [hb.many]
  have : Nonempty V := Fintype.card_pos_iff.mp hb.hn
  obtain ⟨I,fi,ni,H,B,hk,hk',ho,hc,hB,hr⟩ := h V hb
  obtain ⟨d,hd,hu,hs'⟩ := M.degree hb ha M.le
  obtain ⟨P,hp⟩ := regular (I := I) (d := d) R (by exact_mod_cast hu.trans hk)
  have hsize : (Fintype.card (I ⊕ New I R):ℝ) ≤ L * bits (Fintype.card V) := new_size R hk'
  refine ⟨I ⊕ New I R,inferInstance,inferInstance,extend H P B univ,hsize,
    oriented ho,outgoing hc hp hu (M.cost hm.le hs' ?_),
    finish hm hk hp M.le hR hd hu hr ?_⟩
  · have hu' : share (univ : Finset V) = 1 := by
      rw [share,card_univ,div_self (by positivity)]
    rw [hu',one_mul]
    linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_left hB 1) ha.le,
      M.parabola ha.le le_rfl,he]
  linarith only [hsize,mul_le_mul_of_nonneg_right hn.2 hm.le]

end Ramsey.Transversal
