module
public import Ramsey.Window.Action

/-! # A fixed coordinate leaves large orbits on all other coordinates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Channel (Auto Many)
open Parity (triple)

variable {m r : ℕ}

theorem outside {i j : Ix m} (hn : j ≠ i) :
    ∃ w, w ≠ i.val.1 ∧ w ≠ i.val.2 ∧ (j.val.1 = w ∨ j.val.2 = w) := by
  by_contra hc
  have h (x) (h : j.val.1 = x ∨ j.val.2 = x) : x = i.val.1 ∨ x = i.val.2 := by
    by_contra! e
    exact hc ⟨x,e.1,e.2,h⟩
  apply hn
  apply Has.eq
  have hj := diff j
  have ha := h _ (.inl rfl)
  have hb := h _ (.inr rfl)
  unfold Has
  grind

theorem half_names {A : Vert m → Bool} {w u : Vert m} (h : Test A)
    (hw : A w = true) (hu : A u = false) :
    2^m ≤ 2 * (univ.filter fun x => A x = true).card := by
  have he : (univ.filter fun x => ¬A x = true).card ≤
      (univ.filter fun x => A x = true).card := by
    apply card_le_card_of_injOn (triple w u) _ (show Involutive (triple w u)
      from twice w u).injective.injOn
    intro x hx
    have hc := (mem_filter.mp hx).2
    simp [h.linear,hw,hu,Bool.eq_false_iff.mpr hc]
  have := card_filter_add_card_filter_not (s:=univ) fun x => A x = true
  rw [card_univ,card_vert] at this
  omega

theorem many (m r : ℕ) {M : ℝ} (hM : M ≤ (2:ℝ)^m/4) : Many (S m r) M := by
  intro i j hn
  obtain ⟨w,hu,hv,hw⟩ := outside hn
  obtain ⟨B,hB,h₁,h₂,h₃⟩ := one_two hu hv
  let A := fun x => xor (B x) true
  have h : Test A := hB.add (constant true)
  have ha : A w = true := by simp [A,h₁]
  have hb : A i.val.1 = false := by simp [A,h₂]
  have hc : A i.val.2 = false := by simp [A,h₃]
  let O := univ.filter (fun k => ∃ e, Auto (S m r) e ∧ e i = i ∧ e j = k)
  refine ⟨O,?_,fun k hk => (mem_filter.mp hk).2⟩
  let F := O.image (fun k => k.val.1)
  let G := O.image (fun k => k.val.2)
  have hcov : (univ.filter fun x => A x = true) ⊆ F ∪ G := by
    intro x hx
    obtain ⟨e,he,he'⟩ := shift_auto r h (ha.trans (mem_filter.mp hx).2.symm)
    have ei : e i = i := by
      apply Has.eq
      simpa only [shift,hb,hc,Bool.false_eq_true,ite_false] using he' i
    have ej : e j ∈ O := mem_filter.mpr ⟨mem_univ _,e,he,ei,rfl⟩
    have ex : (e j).val.1 = x ∨ (e j).val.2 = x := by
      have hg := he' j
      have heq : shift A w x w = x := shifted ha
      rcases hw with hw|hw <;> rw [hw,heq] at hg <;> unfold Has at hg <;> tauto
    rcases ex with ex|ex
    · exact mem_union_left _ (mem_image.mpr ⟨e j,ej,ex⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e j,ej,ex⟩)
  have hle := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  have hnat : 2^m ≤ 4*O.card := by
    have := half_names h ha hb
    omega
  exact hM.trans ((div_le_iff₀' (by norm_num : (0:ℝ)<4)).mpr (by exact_mod_cast hnat))

end Ramsey.Window
