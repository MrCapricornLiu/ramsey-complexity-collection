module
public import Ramsey.Palette.Witness

@[expose] public section
/-! # Recovering one low term on a product set -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {c d : C}
variable {i : ι} {f : Arr ι X F}

variable {T : Finset ι} {B : Finset C}

omit [DecidableEq ι] [DecidableEq C] in
theorem Rich.surjective [Nonempty X] (h : Rich σ U) (hu : (1 : X → F) ∈ U) :
    Surjective σ := by
  intro c
  by_contra! hn
  exact one_ne_zero (h c _ hu fun x hx => False.elim (hn x hx))

omit [DecidableEq C] in
/-- If, at each distinguished coordinate, one can freely replace the value
by a whole colour class on which f vanishes, then f cannot agree with a sum
of low functions on the region unless it vanishes throughout. -/
theorem Rich.strip [Fintype X] (h : Rich σ U) (P : (ι → X) → Prop)
    (hp : ∀ j ∈ J, ∃ c, ∀ x, P x → ∀ v, σ v = c → P (update x j v) ∧ f (update x j v) = 0)
    {g : Arr ι X F} (hg : g ∈ lows U J) (he : ∀ x, P x → f x = g x) :
    ∀ x, P x → f x = 0 := by
  classical
  induction J using Finset.induction_on generalizing g with
  | empty =>
    have hg' : g = 0 := by simpa [lows] using hg
    subst g
    exact he
  | @insert j J hj ih =>
    obtain ⟨c,hc⟩ := hp j (Finset.mem_insert_self j J)
    obtain ⟨A,hA,a,ha⟩ := h.interpolate c
    rw [lows_insert] at hg
    obtain ⟨p,hp',q,hq,rfl⟩ := Submodule.mem_sup.mp hg
    let r := ∑ v ∈ A, gate j (fun z => a z v) (freeze j v q)
    have hr : r ∈ lows U J := Submodule.sum_mem _ fun v _ =>
      gate_lows _ hj (freeze_lows _ hj hq)
    refine ih (fun k hk => hp k (Finset.mem_insert_of_mem hk)) (Submodule.sub_mem _ hq hr) ?_
    intro x hx
    rw [he x hx, Pi.add_apply, Pi.sub_apply]
    suffices hn : p x = -r x by rw [hn]; abel
    have hrx := ha _ (hp' x) (x j)
    rw [update_eq_self] at hrx
    rw [hrx, show r x = ∑ v ∈ A, a (x j) v * q (update x j v) from Finset.sum_apply _ _ _,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hy,hzero⟩ := hc x hx v (hA _ hv)
    have hz := (he _ hy).symm.trans hzero
    rw [Pi.add_apply] at hz
    rw [eq_neg_of_add_eq_zero_left hz, mul_neg]

omit [DecidableEq ι] [DecidableEq C] in
theorem assign [Nonempty C] (T : Finset ι) (B : Finset C) (he : T.card = B.card) :
    ∃ a : ι → C, (∀ j ∈ T, a j ∈ B) ∧ Set.InjOn a ↑T := by
  classical
  let e := Fintype.equivOfCardEq (α := T) (β := B) (by simpa using he)
  let a := fun j => if hj : j ∈ T then (e ⟨j,hj⟩).val else Classical.arbitrary C
  refine ⟨a, fun j hj => by simp [a, hj], ?_⟩
  intro i hi j hj hij
  change i ∈ T at hi
  change j ∈ T at hj
  simpa [a, hi, hj] using hij

end Ramsey.Palette
