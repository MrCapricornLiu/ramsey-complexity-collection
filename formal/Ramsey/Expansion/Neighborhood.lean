module
public import Ramsey.Expansion.Blank

/-! # The board graph and local satisfaction -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P H F : Type} [Field F] {E : P → Fin 16 → H}

@[simp] theorem mem_neigh {p : P} {h : H} :
    h ∈ neigh E p ↔ ∃ j, E p j = h := by simp [neigh]

theorem edge_mem (E : P → Fin 16 → H) (p : P) (j : Fin 16) : E p j ∈ neigh E p :=
  mem_neigh.mpr ⟨_,rfl⟩

theorem card_neigh (E : P → Fin 16 → H) (p : P) : (neigh E p).card ≤ 16 := by
  unfold neigh
  exact card_image_le.trans (by simp)

def neighborhood (E : P → Fin 16 → H) (A : Finset P) : Finset H :=
  A.biUnion (neigh E)

theorem mem_neighborhood {A : Finset P} {h : H} :
    h ∈ neighborhood E A ↔ ∃ p ∈ A, h ∈ neigh E p := mem_biUnion

theorem neighborhood_mono (E : P → Fin 16 → H) {A B : Finset P} (ha : A ⊆ B) :
    neighborhood E A ⊆ neighborhood E B := by
  intro h hh
  obtain ⟨p,hp,he⟩ := mem_neighborhood.mp hh
  exact mem_neighborhood.mpr ⟨p,ha hp,he⟩

theorem card_neighborhood (E : P → Fin 16 → H) (A : Finset P) :
    (neighborhood E A).card ≤ 16 * A.card := by
  calc
    _ ≤ ∑ p ∈ A, (neigh E p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ A, 16 := sum_le_sum fun p _ => card_neigh E p
    _ = _ := by simp [Nat.mul_comm]

/-- A pigeon is served if a neighbouring hole names it. -/
def served (E : P → Fin 16 → H) (p : P) (y : Holes P H) : Prop :=
  ∃ j, y (E p j) = some p

def sat (E : P → Fin 16 → H) (A : Finset P) (y : Holes P H) : Prop :=
  ∀ p ∈ A, served E p y

def pick (s : Fin 16 → Prop) : Fin 16 :=
  if h : ∃ j, s j then h.choose else 0

/-- Picking a port uses only the labelled neighbours, even with repeated edges. -/
def select (E : P → Fin 16 → H) (p : P) (y : Holes P H) : Fin 16 :=
  pick fun j => y (E p j) = some p

theorem select_eq {p : P} {y : Holes P H} (h : served E p y) :
    y (E p (select E p y)) = some p := by
  unfold select pick
  split_ifs with he
  · exact he.choose_spec
  · exact (he h).elim

theorem select_uses (E : P → Fin 16 → H) (p : P) : Uses (neigh E p) (select E p) := by
  intro x y e
  apply congrArg pick
  funext j
  rw [e _ (edge_mem E p j)]

theorem select_ne {p q : P} {y : Holes P H} (hp : served E p y) (hq : served E q y)
    (hpq : p ≠ q) : E p (select E p y) ≠ E q (select E q y) := by
  intro he
  have hs := select_eq hp
  rw [he, select_eq hq] at hs
  exact hpq (Option.some.inj hs.symm)

def kernel (E : P → Fin 16 → H) (F : Type) [Field F] (A : Finset P) :
    Submodule F (Func P H F) := vanish F (sat E A)

theorem kernel_mono (E : P → Fin 16 → H) (F : Type) [Field F]
    {A B : Finset P} (h : A ⊆ B) : kernel E F A ≤ kernel E F B :=
  vanish_mono F (fun _ hs p hp => hs p (h hp))

theorem sat_setHole {A : Finset P} {h : H} (hh : h ∉ neighborhood E A)
    {y : Holes P H} (hy : sat E A y) (d : Option P) :
    sat E A (update y h d) := by
  intro p hp
  obtain ⟨j,hj⟩ := hy p hp
  have hn : E p j ≠ h :=
    ne_of_mem_of_not_mem (mem_neighborhood.mpr ⟨p,hp,edge_mem E p j⟩) hh
  exact ⟨j,by rw [update_of_ne hn,hj]⟩

theorem kernel_blank {A : Finset P} {h : H} (hh : h ∉ neighborhood E A) :
    ∀ f ∈ kernel E F A, setHole h none f ∈ kernel E F A :=
  fun _ hf _ hy => hf _ (sat_setHole hh hy _)

theorem kernel_fill {A : Finset P} {h : H} {p : P} (hh : h ∉ neighborhood E A)
    (hp : h ∈ neigh E p) :
    ∀ f ∈ kernel E F (insert p A), setHole h (some p) f ∈ kernel E F A := by
  intro f hf y hy
  apply hf
  intro q hq
  rcases mem_insert.mp hq with eq | hq
  · subst q
    obtain ⟨j,hj⟩ := mem_neigh.mp hp
    exact ⟨j,by rw [hj,update_self]⟩
  · exact sat_setHole hh hy _ q hq

variable [Fintype P] [Fintype H]

def reduce (E : P → Fin 16 → H) (F : Type) [Field F] (A : Finset P) :
    Func P H F →ₗ[F] Func P H F :=
  normal (kernel E F A)

theorem reduce_eq {A : Finset P} {f : Func P H F} {y : Holes P H}
    (hy : sat E A y) : reduce E F A f y = f y :=
  (sub_eq_zero.mp (sub_normal (kernel E F A) f y hy)).symm

theorem reduce_empty (E : P → Fin 16 → H) (f : Func P H F) : reduce E F ∅ f = f := by
  funext y
  exact reduce_eq (fun p hp => (notMem_empty _ hp).elim)

theorem reduce_uses {S : Finset H} {f : Func P H F} (hf : Uses S f)
    (E : P → Fin 16 → H) (A : Finset P) :
    Uses (S ∪ neighborhood E A) (reduce E F A f) := by
  apply Uses.of_blank
  intro h hh y
  have hs : h ∉ S := fun h' => hh (mem_union_left _ h')
  have ha : h ∉ neighborhood E A := fun h' => hh (mem_union_right _ h')
  exact congrFun (normal_blank (kernel_blank ha) (hf.setHole hs _)) y

theorem reduce_insert {S : Finset H} {f : Func P H F} (hf : Uses S f)
    {A : Finset P} {h : H} {p : P} (hs : h ∉ S)
    (hh : h ∉ neighborhood E A) (hp : h ∈ neigh E p) :
    reduce E F (insert p A) f = reduce E F A f :=
  normal_transfer (kernel_mono _ _ (subset_insert _ _)) (kernel_fill hh hp)
    (kernel_blank hh) (hf.setHole hs _)

end Ramsey.Expansion
