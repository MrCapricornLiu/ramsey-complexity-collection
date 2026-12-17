module
public import Ramsey.Unary.Cover

@[expose] public section
/-! # Common neighborhoods imply mixed detection for the constant code

We need exactness in higher degrees because a local decomposition can
change when the candidate for one row changes. Each extra cochain
coordinate costs one in the common-neighborhood hypothesis. The two
degrees lost on intersecting stars are recovered by dropping a row
and a missing-coordinate term together.
-/
noncomputable section
open Function
open scoped Classical
namespace Ramsey.Unary

variable {ι V F : Type} [DecidableEq ι] [Field F]
variable {R : V → V → Prop} {A : ι → V → Prop} {T J : Finset ι}
variable {i j : ι} {n t : ℕ} {f : List V → Arr ι V F}

private lemma take_piece (h : ClosedAt R A i T (insert j J) t f) :
    ∃ p : List V → Arr ι V F, (∀ l, p l ∈ low (base V F) j) ∧
    ∀ l : List V, l.length = t+1 → On A i l → diff f l - p l ∈ modulus F R A T J l := by
  have step (l : List V) : ∃ v ∈ low (base V F) j,
      l.length = t+1 → On A i l → diff f l - v ∈ modulus F R A T J l := by
    by_cases hl : l.length = t+1 ∧ On A i l
    · have hc := h l hl.1 hl.2
      rw [modulus_insert] at hc
      obtain ⟨p, hp, b, hb, he⟩ := Submodule.mem_sup.mp hc
      exact ⟨p, hp, fun _ _ => by rw [← he, add_sub_cancel_left]; exact hb⟩
    refine ⟨0, Submodule.zero_mem _, fun x y => ?_⟩
    exact (hl ⟨x,y⟩).elim
  choose p hp he using step
  exact ⟨p, hp, he⟩

private lemma piece_closed {p : List V → Arr ι V F}
    (hp : ∀ l, p l ∈ low (base V F) j)
    (he : ∀ l : List V, l.length = t+1 → On A i l →
      diff f l - p l ∈ modulus F R A T J l)
    (hd : ∀ l : List V, l.length = t+1+1 →
      Detects (base V F) (grid R (link R A l)) T j J) :
    ClosedAt R A i (T.erase j) J (t+1) p := by
  intro l hl hon
  apply hd l hl
  refine ⟨diff_mem _ _ _ (fun k _ _ => hp k), ?_⟩
  have mem : diff (fun l => diff f l - p l) l ∈ modulus F R A T J l := by
    refine diff_mem _ _ _ fun k hk hkl => modulus_mono hkl ?_
    exact he _ (by omega) (fun v hv => hon _ (hkl hv))
  rw [diff_sub, diff_diff, zero_sub] at mem
  exact (Submodule.neg_mem_iff _).mp mem

private lemma adjust_piece [Fintype V] [Nonempty V]
    (hj : j ∉ J) {p : List V → Arr ι V F}
    (hp : ∀ l, p l ∈ low (base V F) j)
    (he : ∀ l : List V, l.length = t+1 → On A i l →
      diff f l - p l ∈ modulus F R A T J l)
    (hg : ∃ g, ∀ l : List V, l.length = t+1 → On A i l →
      p l - diff g l ∈ modulus F R A (T.erase j) J l) :
    ∃ w : List V → Arr ι V F, (∀ l, w l ∈ low (base V F) j) ∧
      ClosedAt R A i T J t (fun l => f l - w l) := by
  obtain ⟨g,hg⟩ := hg
  let v := Classical.arbitrary V
  refine ⟨fun l => freeze j v (g l), fun l => freeze_isLow _ _ _, ?_⟩
  intro l hl hon
  have hs := freeze_modulus v (Finset.notMem_erase j T) hj (hg _ hl hon)
  rw [map_sub, freeze_constant v (hp l)] at hs
  rw [diff_sub, diff_map g (freeze j v) (map_zero _) (map_sub _)]
  have hs' := modulus_rows (Finset.erase_subset j T) J hs
  simpa only [sub_add_sub_cancel] using
    (modulus F R A T J l).add_mem (he _ hl hon) hs'

theorem exact_links [Fintype V] [Nonempty V] (sym : ∀ x y, R x y → R y x)
    (he : Extend R A n) (hj : J ⊆ T) (h : T.card + J.card + t ≤ n) :
    ExactAt F R A i T J t := by
  induction J using Finset.induction_on generalizing T i t A n with
  | empty => exact exact_empty sym he (by omega)
  | @insert j J hj' ih =>
    have hjT := hj (Finset.mem_insert_self _ _)
    have hJT : J ⊆ T := fun _ hx => hj (Finset.mem_insert_of_mem hx)
    have hJe : J ⊆ T.erase j := fun _ hx => Finset.mem_erase.mpr
      ⟨by rintro rfl; exact hj' hx, hJT hx⟩
    rw [Finset.card_insert_of_notMem hj'] at h
    have hT := Finset.card_erase_add_one hjT
    intro f hf
    obtain ⟨p,hp,hr⟩ := take_piece hf
    have hc : ClosedAt R A i (T.erase j) J (t+1) p := by
      refine piece_closed hp hr fun l hl => detect_of_exact sym hJe ?_
      have hlk : Extend R (link R A l) ((T.erase j).card + J.card) :=
        extend_link he l (by omega)
      exact ih hlk hJe (by omega)
    have hq : ExactAt F R A i (T.erase j) J (t+1) := ih he hJe (by omega)
    obtain ⟨w,hw,hc'⟩ := adjust_piece hj' hp hr (hq p hc)
    have hq' : ExactAt F R A i T J t := ih he hJT (by omega)
    obtain ⟨g,hg⟩ := hq' _ hc'
    refine ⟨g, fun l hl hon => ?_⟩
    rw [modulus_insert]
    have hm := hg l hl hon
    exact Submodule.mem_sup.mpr ⟨_, hw l, _, hm, by abel⟩

theorem regular_of_extend [Fintype V] [Nonempty V] {q : ℕ}
    (sym : ∀ x y, R x y → R y x) (he : Extend R A (2*q-2)) (hs : T.card ≤ q) :
    Regular (base V F) (grid R A) T := by
  intro i hi J hJ
  have hc := Finset.card_le_card hJ
  have ht := Finset.card_erase_add_one hi
  exact detect_of_exact sym hJ (exact_links sym he hJ (by omega))

end Ramsey.Unary
