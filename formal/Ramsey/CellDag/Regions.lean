module
public import Ramsey.CellDag.GridGoal
public import Ramsey.CellLens.Interpolation

/-! # Closing unary restrictions by interpolation and one extra point -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey Local CellTree CellLens Parity

variable {m n : ℕ} {g : RG m} {L : Rows g n} {S T : Set (Assignment m)}

theorem degree_pos (hm : 32 ≤ m) : 1 ≤ degree m := by
  have h : roots m ≤ m := Nat.sqrt_le_self _
  unfold degree
  omega

theorem Closed.top (m : ℕ) : Closed (Set.univ : Set (Assignment m)) := by
  intro x hx
  exact (hx (Set.mem_univ _)).elim

theorem Closed.inter (h : Closed S) (ht : Closed T) : Closed (S ∩ T) := by
  intro x hx
  by_cases hs : x ∈ S
  · obtain ⟨f,hf,hx',h⟩ := ht x fun e => hx ⟨hs,e⟩
    exact ⟨f,hf,hx',fun y hy => h y hy.2⟩
  obtain ⟨f,hf,hx',h⟩ := h x hs
  exact ⟨f,hf,hx',fun y hy => h y hy.1⟩

theorem Closed.family {J : Type} (p : J → Set (Assignment m)) (hp : ∀ j, Closed (p j)) :
    Closed {x | ∀ j, x ∈ p j} := by
  intro x hx
  change ¬∀ j, _ at hx
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  obtain ⟨f,hf,he,h⟩ := hp j x hj
  exact ⟨f,hf,he,fun y hy => h _ (hy j)⟩

theorem Closed.bit (hd : 1 ≤ degree m) (i : Variable m) (b : Bool) :
    Closed {x : Assignment m | x i = b} := by
  intro x hx
  change x i ≠ b at hx
  have hv : coord i ∈ V (Variable m) (degree m) := V_mono _ hd (coord_V _)
  cases b
  · refine ⟨1 - coord i, Submodule.sub_mem _ (one_V _ _) hv,?_,?_⟩
    · simp [coord,show x i = true by cases h : x i <;> simp_all]
    intro y hy
    change y i = false at hy
    simp [coord,hy]
  refine ⟨coord i,hv,by simp [coord,hx],?_⟩
  intro y hy
  change y i = true at hy
  simp [coord,hy]

theorem Closed.restrict (hS : Closed S) (hd : 1 ≤ degree m) (i : Position m)
    {J : Finset (Vert m)} (h : Interp (degree m-1) J)
    (p : Vert m → Prop) (hp : ∀ v, p v → v ∈ J) : Closed {x ∈ S | p (atName i x)} := by
  apply hS.inter
  intro x hx
  let T := J.filter p
  have hi : Interp (degree m-1) T := interp_subset h (filter_subset _ _)
  have hn : atName i x ∉ T := fun hh => hx (mem_filter.mp hh).2
  obtain ⟨f,hf,he,hf'⟩ := separate hi hn
  rw [Nat.sub_add_cancel hd] at hf
  refine ⟨_,pull (slot i) hf,he,fun y hy => ?_⟩
  exact hf' _ (mem_filter.mpr ⟨hp _ hy,hy⟩)

theorem Closed.name (hd : 1 ≤ degree m) (i : Position m) (v : Vert m) :
    Closed {x : Assignment m | atName i x = v} := by
  have h := Closed.family (fun j => {x : Assignment m | x (slot i j) = v j})
    (fun j => Closed.bit hd _ _)
  convert h using 1
  exact Set.ext fun x => funext_iff

theorem Closed.centre (hd : 1 ≤ degree m) (c : Bool) (T : Finset (Position m))
    (v : Position m → Vert m) : Closed (CellDag.centre c T v) := by
  apply (Closed.bit hd none c).inter
  have h := Closed.family (fun i : T => {x : Assignment m | atName i x = v i})
    (fun _ => Closed.name hd _ _)
  change Closed {x : Assignment m | ∀ i ∈ T, atName i x = v i}
  simpa using h

theorem Cached.vacant {R H} (h : Cached R L H) (hm : 32 ≤ m) : Stored L ∅ := by
  let i : Pairs m := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by exact Nat.zero_lt_succ _⟩
  exact (h.1 i 0).mono (Set.empty_subset _)

end Ramsey.CellDag
