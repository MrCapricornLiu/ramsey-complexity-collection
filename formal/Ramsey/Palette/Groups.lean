module
public import Ramsey.Palette.Sharp

@[expose] public section

/-! # A partition into groups of rows with one spare colour per group -/

noncomputable section
open Function Equiv Finset
namespace Ramsey.Palette

variable {ι C : Type} [DecidableEq ι] [DecidableEq C]
variable {T D J : Finset ι} {R B : Finset C}

/-- Each row starts with its own colour in R \ B. The tag sends it to
a spare colour in B. Rows in D have pairwise different tags. -/
structure Groups (T D : Finset ι) (R B : Finset C) where
  a : ι → C
  tag : C → C
  inj : Set.InjOn a ↑T
  start : ∀ j ∈ T, a j ∈ R \ B
  onto : ∀ c ∈ R \ B, ∃ j ∈ T, a j = c
  spare : ∀ j ∈ T, tag (a j) ∈ B
  fixed : ∀ c ∉ R \ B, tag c = c
  distinct : Set.InjOn (tag ∘ a) ↑D
  inside : B ⊆ R

omit [DecidableEq ι] in
theorem groups_exist (hd : D ⊆ T) (hb : B.Nonempty) (hs : B ⊆ R)
    (he : B.card = D.card) (hc : (R \ B).card = T.card) :
    Nonempty (Groups T D R B) := by
  classical
  obtain ⟨v,hv⟩ := hb
  let _ : Nonempty C := ⟨v⟩
  obtain ⟨a,ha,ia⟩ := assign T _ hc.symm
  obtain ⟨b,hb,ib⟩ := assign D _ he.symm
  let b' := fun j => if j ∈ D then b j else v
  have hsur : T.image a = R \ B := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr ha)
    rw [hc,card_image_of_injOn ia]
  let tag := fun c => if h : ∃ j ∈ T, a j = c then b' h.choose else c
  have ht (j) (hj : j ∈ T) : tag (a j) = b' j := by
    have h : ∃ k ∈ T, a k = a j := ⟨j,hj,rfl⟩
    rw [show tag (a j) = b' h.choose from dite_eq_left h]
    exact congrArg b' (ia h.choose_spec.1 hj h.choose_spec.2)
  refine ⟨⟨a,tag,ia,ha,?_,?_,?_,?_,hs⟩⟩
  · intro c h
    exact mem_image.mp (hsur.symm ▸ h : c ∈ T.image a)
  · intro j hj
    rw [ht j hj]
    exact iteInduction (fun h => hb j h) (fun _ => hv)
  · intro c h
    exact dite_eq_right (fun ⟨j,hj,e⟩ => h (e ▸ ha j hj))
  · intro j hj k hk e
    change j ∈ D at hj
    change k ∈ D at hk
    apply ib hj hk
    simpa only [Function.comp_apply, ht j (hd hj), ht k (hd hk), b', ite_eq_left hj, ite_eq_left hk] using e

namespace Groups

variable (G : Groups T D R B)

omit [DecidableEq ι] in
theorem different {j : ι} (hj : j ∈ T) : G.a j ≠ G.tag (G.a j) := by
  intro e
  exact (mem_sdiff.mp (G.start j hj)).2 (e.symm ▸ G.spare j hj)

omit [DecidableEq ι] in
theorem in_range {c : C} (h : c ∈ R) : G.tag c ∈ R := by
  by_cases hc : c ∈ R \ B
  · obtain ⟨j,hj,rfl⟩ := G.onto c hc
    exact G.inside (G.spare j hj)
  rwa [G.fixed c hc]

def point (p : Perm C) : ι → C := fun j => if j ∈ T then p (G.a j) else G.a j

theorem point_of {j : ι} (hj : j ∈ T) (p : Perm C) : G.point p j = p (G.a j) :=
  ite_eq_left hj

theorem legal {p : Perm C} (h : ∀ c, G.tag (p c) = G.tag c) :
    (board id R).K T (G.point p) := by
  constructor
  · intro j hj
    rw [id, G.point_of hj]
    by_contra hn
    have hf := G.fixed (p (G.a j)) (fun h => hn (mem_sdiff.mp h).1)
    exact hn (hf ▸ (h (G.a j)).symm ▸ G.inside (G.spare j hj))
  · intro j hj k hk he
    apply G.inj hj hk
    apply p.injective
    simpa only [Function.comp_apply, id_eq, G.point_of hj, G.point_of hk] using he

/-- Composing with the transposition in row j changes no other row. -/
theorem swap_point (p : Perm C) {j : ι} (hj : j ∈ T) :
    G.point (p * swap (G.a j) (G.tag (G.a j))) =
      update (G.point p) j (p (G.tag (G.a j))) := by
  funext k
  by_cases h : k = j
  · subst k
    rw [G.point_of hj,Perm.mul_apply,swap_apply_left,update_self]
  rw [update_of_ne h]
  by_cases hk : k ∈ T
  · have ne : G.a k ≠ G.tag (G.a j) :=
      fun e => (mem_sdiff.mp (G.start k hk)).2 (e.symm ▸ G.spare j hj)
    rw [G.point_of hk,G.point_of hk,Perm.mul_apply,
      swap_apply_of_ne_of_ne (fun e => h (G.inj hk hj e)) ne]
  simp [point,hk]

omit [DecidableEq ι] in
theorem swap_tag {j : ι} (hj : j ∈ T) (v : C) :
    G.tag (swap (G.a j) (G.tag (G.a j)) v) = G.tag v := by
  have h := G.fixed (G.tag (G.a j)) (fun hh => (mem_sdiff.mp hh).2 (G.spare j hj))
  by_cases e : v = G.a j
  · subst v; rwa [swap_apply_left]
  by_cases e' : v = G.tag (G.a j)
  · subst v; rw [swap_apply_right,h]
  rw [swap_apply_of_ne_of_ne e e']

/-- Fix all but one row in each group. The identity is the only
tag-preserving permutation for which the tuple also avoids the spares. -/
theorem rigidity {p : Perm C} (ht : ∀ c, G.tag (p c) = G.tag c)
    (hp : ∀ j ∈ T \ D, G.point p j = G.a j) (ha : ∀ j ∈ T, G.point p j ∉ B) :
    p = 1 := by
  have fixed (j) (hj : j ∈ T) (hn : j ∉ D) : p (G.a j) = G.a j :=
    (G.point_of hj p).symm.trans (hp j (mem_sdiff.mpr ⟨hj,hn⟩))
  have h (j) (hj : j ∈ T) : p (G.a j) = G.a j := by
    by_cases hn : j ∈ D
    · obtain ⟨k,hk,he⟩ := G.onto _ (mem_sdiff.mpr ⟨(G.legal ht).1 j hj,ha j hj⟩)
      rw [G.point_of hj, id_eq] at he
      have hd : k ∈ D := by
        by_contra hk'
        exact hk' ((G.inj hk hj (p.injective ((fixed k hk hk').trans he))).symm ▸ hn)
      rw [← he]
      exact congrArg G.a (G.distinct hd hn ((congrArg G.tag he).trans (ht _)))
    exact fixed j hj hn
  have h' (c) (hc : c ∈ R \ B) : p c = c := by
    obtain ⟨j,hj,rfl⟩ := G.onto c hc
    exact h j hj
  apply Perm.ext
  intro c
  change p c = c
  by_cases hc : c ∈ R \ B
  · exact h' c hc
  have hn : p c ∉ R \ B := by
    intro he
    exact hc (p.injective (h' _ he) ▸ he)
  exact (G.fixed _ hn).symm.trans ((ht c).trans (G.fixed c hc))

end Groups
end Ramsey.Palette
