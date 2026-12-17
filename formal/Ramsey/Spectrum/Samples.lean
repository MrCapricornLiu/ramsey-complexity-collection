module
public import Ramsey.Spectrum.Star

/-! # Realization in the graph model and in an arbitrary injective prefix -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Function
namespace Ramsey.Spectrum

theorem realize {ι X : Type} [LinearOrder ι] {i j : ι} (h : i < j)
    (z : X) (A : Set X) :
    ∃ a : Sample ι X Unit, Star (sampled (alwaysOn ι) a) i j z A := by
  let a : Sample ι X Unit := fun k x =>
    ((), fun l y => decide (k < l ∧ (k = i → l = j → y = z → x ∈ A)))
  have edge_iff (x : ι → X) (k l : ι) (hl : k < l) :
      (a k (x k)).2 l (x l) ≠ (a l (x l)).2 k (x k) ↔
        (k = i → l = j → x l = z → x k ∈ A) := by
    simp [a,hl,not_lt_of_ge hl.le]
  refine ⟨a,fun S x => ⟨fun hp hi hj =>
    (edge_iff x i j h).mp (hp.2 i hi j hj h.ne) rfl rfl,?_⟩⟩
  intro hx
  refine ⟨fun _ _ => trivial,?_⟩
  intro k hk l hl hkl
  rcases lt_or_gt_of_ne hkl with he | he
  · apply (edge_iff _ _ _ he).mpr
    rintro rfl rfl
    exact hx hk hl
  apply Ne.symm
  apply (edge_iff _ _ _ he).mpr
  rintro rfl rfl
  exact hx hl hk

theorem restrict_surjective {ι X V : Type} (p : ι → X → V)
    (hp : Injective (uncurry p)) (a : Sample ι X Unit) :
    ∃ g : BitsGraph V, restrictRows p g = a := by
  classical
  let read : V → Option (ι × X) := Function.partialInv (uncurry p)
  have he (i : ι) (x : X) : read (p i x) = some (i,x) :=
    Function.partialInv_left hp (i,x)
  let g : BitsGraph V := fun x y =>
    match read x, read y with
    | some (i,u),some (j,v) => (a i u).2 j v
    | _,_ => false
  refine ⟨g,?_⟩
  funext i x
  apply Prod.ext (Subsingleton.elim _ _)
  funext j y
  simp [restrictRows,g,he]

theorem graph_of_sampling (hp : SamplingGoal) : GraphGoal := by
  intro b l t D hl ht hd ι _ i j hij
  obtain ⟨A,ha⟩ := hp b l D hd
  obtain ⟨a,h⟩ := realize hij (fun _ => false) A
  exact ⟨A,a,h,fun F _ => (star_iff hij.ne h hl ht F).trans (ha F)⟩

theorem prefix_of_graph (hg : GraphGoal) : PrefixGoal := by
  intro m a b D hb hd e p hp i j hij
  obtain ⟨A,s,h,he⟩ := hg b (b/32) (b/8) D (by omega) (by omega) hd (Positions m) i j hij
  obtain ⟨g,eq⟩ := restrict_surjective _ (embed_inj e p hp) s
  refine ⟨A,g,by rw [eq]; exact h,?_⟩
  intro F _
  unfold Tested
  rw [eq]
  exact he F

end Ramsey.Spectrum
