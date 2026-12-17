module
public import Ramsey.Shift.Blocks
public import Ramsey.Shift.Matching

/-! # Isolating a disagreement at minimum potential -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Shift
open Parity (K)

variable {I X H A J V : Type} {C : X → I → Bool}
    (S : Shifts J A V)

def route (g : A → X → I → K) (v : V) (j : J) (i : I) (z : X) : K :=
  if h : ∃ a, S.loc j a = v then g h.choose z i else 0

variable [Fintype I] [Fintype J]

omit [Fintype J] in
theorem retrieve (g : A → X → I → K) {j v a} (e : S.loc j a = v) (x z : X) :
    term C (route S g v) x j z = readBit C (g a z) x z := by
  have h : ∃ b, S.loc j b = v := ⟨a,e⟩
  have he : h.choose = a := S.unique j (h.choose_spec.trans e.symm)
  simp only [term,route,h,dite_eq_left,he,readBit]

include S

theorem isolate (T : Tags C H A) (h : H) :
    ∃ f : V → J → I → X → K, ∀ x (z : J → X),
      (∀ v, ∑ j, term C (f v) x j (z j) = 0) → ∀ j, T.tag h x = T.tag h (z j) := by
  choose g hg using probe T h
  refine ⟨route S g,fun x z hz => ?_⟩
  by_contra! hne
  let a := T.tag h x
  let bad := univ.filter fun j => a ≠ T.tag h (z j)
  have hbad : bad.Nonempty := by simpa [bad,a,Finset.Nonempty] using hne
  obtain ⟨j,hj,least⟩ := bad.exists_min_image (S.price a) hbad
  have hij : a ≠ T.tag h (z j) := (mem_filter.mp hj).2
  have he := hz (S.loc j a)
  have zero (k) (hne' : k ≠ j) :
      term C (route S g (S.loc j a)) x k (z k) = 0 := by
    by_cases hk : ∃ c, S.loc k c = S.loc j a
    · obtain ⟨c,hc⟩ := hk
      rw [retrieve S g hc]
      apply (hg c (z k) x).1
      by_contra e
      exact (S.earlier j a k c hne'.symm hc.symm).not_ge
        (least k (mem_filter.mpr ⟨mem_univ _,e⟩))
    simp [term,route,hk]
  rw [Fintype.sum_eq_single j zero,retrieve S g rfl,(hg a (z j) x).2 rfl hij] at he
  exact one_ne_zero he

theorem measure [Fintype H] [Fintype V] (T : Tags C H A) :
    Fintype.card H * Fintype.card V ∈ lengths C (fun _ : J → X => True) := by
  choose f hf using isolate S T
  let e := Fintype.equivFinOfCardEq (Fintype.card_prod (α:=H) (β:=V))
  refine ⟨fun i => f (e.symm i).1 (e.symm i).2,fun x z _ => ⟨?_,?_⟩⟩
  · intro hz j
    symm
    apply T.separate
    intro h
    refine hf h x z (fun v => ?_) j
    simpa only [e.symm_apply_apply] using hz (e (h,v))
  intro he i
  obtain rfl := (funext he : z = fun _ => x)
  simp [term]

end Ramsey.Shift
