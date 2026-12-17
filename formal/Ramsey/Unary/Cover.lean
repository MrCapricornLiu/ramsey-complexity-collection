module
public import Ramsey.Unary.Cochain
public import Ramsey.Unary.Model

@[expose] public section
/-! # Neighborhoods and quotients

Faces are lists of candidates at an extra row. Their links are obtained
by intersecting the other rows with the common neighborhood. On a link
we work modulo functions that vanish there, and sums missing one of a
specified set of rows. All functions are still defined on full choices.
-/
noncomputable section
open Function
open scoped Classical
namespace Ramsey.Unary

variable {ι V F : Type} [DecidableEq ι] [Field F]
variable {R : V → V → Prop} {A : ι → V → Prop} {T J : Finset ι}
variable {i j : ι} {n t : ℕ}

/-- Candidate sets in the common link of a list. -/
def link (R : V → V → Prop) (A : ι → V → Prop) (l : List V) : ι → V → Prop :=
  fun j x => A j x ∧ ∀ u ∈ l, R x u

omit [DecidableEq ι] in
theorem link_nil (R : V → V → Prop) (A : ι → V → Prop) : link R A [] = A := by
  funext i x
  simp [link]

omit [DecidableEq ι] in
theorem extend_link (h : Extend R A n) (l : List V) (ht : t + l.length ≤ n) :
    Extend R (link R A l) t := by
  intro j W hW
  have hc : (W ∪ l.toFinset).card ≤ n := by
    apply (Finset.card_union_le _ _).trans
    exact (Nat.add_le_add hW (List.toFinset_card_le l)).trans ht
  obtain ⟨x, hx, hR⟩ := h j _ hc
  refine ⟨x, ⟨hx, fun y hy => hR y ?_⟩, fun y hy => hR y (Finset.mem_union_left _ hy)⟩
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr hy)

/-- The modulus for the link indexed by l. -/
def modulus (F : Type) [Field F] (R : V → V → Prop) (A : ι → V → Prop)
    (T J : Finset ι) (l : List V) : Submodule F (Arr ι V F) :=
  vanish F ((grid R (link R A l)).K T) ⊔ lows (base V F) J

variable {k l : List V}

theorem modulus_mono (hkl : k ⊆ l) :
    modulus F R A T J k ≤ modulus F R A T J l := by
  refine sup_le_sup (vanish_mono F ?_) le_rfl
  intro x hx
  exact ⟨fun j hj => ⟨(hx.1 j hj).1, fun v hv => (hx.1 j hj).2 v (hkl hv)⟩, hx.2⟩

theorem modulus_rows (ht : T ⊆ J) (E : Finset ι) :
    modulus F R A T E l ≤ modulus F R A J E l :=
  sup_le_sup (vanish_mono F fun _ => (grid R (link R A l)).shrink ht) le_rfl

theorem modulus_terms (hj : J ⊆ T) (E : Finset ι) :
    modulus F R A E J l ≤ modulus F R A E T l :=
  sup_le_sup le_rfl (iSup₂_le fun _ hi => low_le_lows _ (hj hi))

theorem modulus_insert (j : ι) (T J : Finset ι) :
    modulus F R A T (insert j J) l =
      low (base V F) j ⊔ modulus F R A T J l := by
  rw [modulus, modulus, lows_insert, sup_left_comm]

theorem freeze_constant (v : V) {f : Arr ι V F} (hf : f ∈ low (base V F) j) :
    freeze j v f = f := by
  funext x
  rw [freeze_apply]
  exact (hf x v (x j)).trans (by simp)

theorem freeze_isLow (v : V) (f : Arr ι V F) (j : ι) :
    freeze j v f ∈ low (base V F) j := by
  intro a x y
  simp [freeze_apply]

theorem freeze_modulus [Fintype V] (v : V) (hj : j ∉ T) (hj' : j ∉ J)
    {f : Arr ι V F} (hf : f ∈ modulus F R A T J l) :
    freeze j v f ∈ modulus F R A T J l := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Submodule.mem_sup.mpr
    ⟨_, along_vanish _ ((grid R (link R A l)).free hj) ha,
      _, freeze_lows v hj' hb, rfl⟩

def On (A : ι → V → Prop) (i : ι) (l : List V) : Prop := ∀ v ∈ l, A i v

def ClosedAt (R : V → V → Prop) (A : ι → V → Prop) (i : ι)
    (T J : Finset ι) (t : ℕ) (f : List V → Arr ι V F) : Prop :=
  ∀ l : List V, l.length = t + 1 → On A i l → diff f l ∈ modulus F R A T J l

def ExactAt (F : Type) [Field F] (R : V → V → Prop) (A : ι → V → Prop)
    (i : ι) (T J : Finset ι) (t : ℕ) : Prop :=
  ∀ f : List V → Arr ι V F, ClosedAt R A i T J t f →
    ∃ g, ∀ l : List V, l.length = t → On A i l →
      f l - diff g l ∈ modulus F R A T J l

/-- The augmented part of exactness is detection at the missing row. -/
theorem detect_of_exact [Fintype V] (sym : ∀ x y, R x y → R y x)
    (hj : J ⊆ T.erase i)
    (h : ExactAt F R A i (T.erase i) J 0) :
    Detects (base V F) (grid R A) T i J := by
  intro f hf
  have cl : ClosedAt R A i (T.erase i) J 0 (fun _ => f) := by
    intro l hl hon
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    have hv := hon v (by simp)
    rw [diff_cons, diff_nil, sub_zero]
    have hfix := freeze_constant v hf.1
    rw [← hfix]
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hf.2
    rw [← he, map_add]
    refine Submodule.mem_sup.mpr ⟨_, ?_, _, freeze_lows v
      (fun hji => Finset.notMem_erase _ _ (hj hji)) hb, rfl⟩
    intro x hx
    rw [freeze_apply]
    apply ha
    have hA (j : ι) (hjt : j ∈ T) (hne : j ≠ i) :=
      hx.1 j (Finset.mem_erase.mpr ⟨hne, hjt⟩)
    constructor
    · intro j hjt
      by_cases e : j = i
      · simpa [e] using hv
      rw [update_of_ne e]
      exact (hA j hjt e).1
    · intro j hjt k hkt hjk
      by_cases e : j = i
      · subst j
        rw [update_self, update_of_ne hjk.symm]
        exact sym _ _ ((hA k hkt hjk.symm).2 v (by simp))
      by_cases d : k = i
      · subst k
        rw [update_self, update_of_ne e]
        exact (hA j hjt e).2 v (by simp)
      rw [update_of_ne e, update_of_ne d]
      exact hx.2 _ (Finset.mem_erase.mpr ⟨e, hjt⟩) _
        (Finset.mem_erase.mpr ⟨d, hkt⟩) hjk
  obtain ⟨g, hg⟩ := h _ cl
  have hh := hg [] rfl (by simp [On])
  simpa only [modulus, link_nil, diff_nil, sub_zero] using hh

/-- With no missing coordinates, choose a cone point for each tuple. -/
theorem exact_empty (sym : ∀ x y, R x y → R y x) (he : Extend R A n) (ht : T.card ≤ n) :
    ExactAt F R A i T ∅ t := by
  intro f hf
  choose a hA hR using fun x : ι → V =>
    he i (T.image x) (Finset.card_image_le.trans ht)
  refine ⟨fun k x => f (a x :: k) x, ?_⟩
  intro l hl hon
  apply (show vanish F ((grid R (link R A l)).K T) ≤ modulus F R A T ∅ l from le_sup_left)
  intro x hx
  rw [Pi.sub_apply, diff_cone]
  have h := hf (a x :: l) (by simp [hl]) (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hA x
    · exact hon _ hv)
  have h0 : lows (base V F) (∅ : Finset ι) = ⊥ :=
    bot_unique (iSup₂_le fun _ h' => (Finset.notMem_empty _ h').elim)
  rw [modulus, h0, sup_bot_eq] at h
  apply h x
  refine ⟨fun j hj => ⟨(hx.1 j hj).1, fun v hv => ?_⟩, hx.2⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact sym _ _ (hR x _ (Finset.mem_image_of_mem x hj))
  exact (hx.1 j hj).2 v hv

end Ramsey.Unary
