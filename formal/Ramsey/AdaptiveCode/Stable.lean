module
public import Ramsey.AdaptiveCode.Grid

/-! # Restricted grid levels and the mixed ideal -/
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {ι X F : Type} [Field F] [Fintype ι] [DecidableEq ι]
    {A : ι → Filtration F X} {G : Family ι X} {U : Submodule F (X → F)}
    {q p a b w d j : ℕ} {f g : Arr ι X F}

lemma grid_width (hl : ∀ i, (A i).V d ≤ U) (hj : j ≤ p*d) :
    gridLevel A j ≤ widthSpace U p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,f,hu,hf,rfl⟩
  let B := univ.filter fun i => d < u i
  have hB : B.card ≤ p := by
    have hh : B.card * (d+1) ≤ p*d := calc
      _ = ∑ _i ∈ B, (d+1) := by simp
      _ ≤ ∑ i ∈ B, u i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, u i := sum_le_sum_of_subset (subset_univ B)
      _ ≤ _ := hu.trans hj
    nlinarith
  apply box_le_width _ hB
  refine mem_box.mpr fun i hi x => ?_
  have hi' : u i ≤ d := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  let c := ∏ t ∈ univ.erase i, f t (x t)
  convert U.smul_mem c (hl i ((A i).mono hi' (hf i))) using 1
  ext y
  change (∏ t, f t (update x i y t)) = c * f i y
  rw [← mul_prod_erase _ _ (mem_univ i),update_self,mul_comm]
  congr 1
  exact prod_congr rfl fun t ht => by rw [update_of_ne (mem_erase.mp ht).1]

def mask (F : Type) [Field F] (G : Family ι X) (S : Finset ι) : Arr ι X F :=
  fun x => if G.K S x then 0 else 1

omit [Fintype ι] in
lemma masked (S : Finset ι) (hs : S.card ≤ 2) (hf : f ∈ widthSpace U p) :
    mask F G S * f ∈ idealSpace U G (p+2) := by
  suffices widthSpace U p ≤
      (idealSpace U G (p+2)).comap (LinearMap.mul F _ (mask F G S)) from this hf
  refine iSup₂_le fun B hB g hg => ?_
  change mask F G S * g ∈ idealSpace U G (p+2)
  apply part_le_ideal U G ((card_union_le B S).trans (Nat.add_le_add hB hs))
  constructor
  · intro x hx
    simp [mask,G.shrink (subset_union_right (s₁ := B) (s₂ := S)) hx]
  · refine mem_box.mpr fun i hi x => ?_
    have h : ∀ y, mask F G S (update x i y) = mask F G S x := by
      intro y
      have he : ∀ j ∈ S, update x i y j = x j := fun j hj =>
        update_of_ne (show j ≠ i from fun h => hi (mem_union_right B (h ▸ hj))) _ _
      have he' : G.K S (update x i y) ↔ G.K S x :=
        ⟨G.locality he,G.locality fun j hj => (he j hj).symm⟩
      simp only [mask,he']
    convert U.smul_mem (mask F G S x)
      (mem_box.mp hg i (fun h => hi (mem_union_left S h)) x) using 1
    ext y
    exact congrArg (· * g (update x i y)) (h y)

lemma input_grid (hl : ∀ i, (A i).V d ≤ U) (hj : j ≤ p*d)
    {T : Set (ι → X)} (ht : violation G T) (hf : f ∈ gridLevel A j)
    (hx : ∀ x, f x ≠ 0 → x ∈ T) : f ∈ idealSpace U G (p+2) := by
  obtain ⟨S,hS,hs⟩ := ht
  have he : mask F G S * f = f := by
    funext x
    by_cases h : f x = 0
    · simp [h]
    · simp [mask,hs x (hx x h)]
  exact he ▸ masked (G := G) S hS (grid_width hl hj hf)

variable [Fintype X]

lemma box_disjoint (hr : ∀ S : Finset ι, S.card ≤ q → Regular U G S) :
    Disjoint (idealSpace U G q) (boxSpace U ∅) := by
  induction q with
  | zero => rw [ideal_zero]; exact disjoint_bot_left
  | succ q ih =>
    rw [Submodule.disjoint_def]
    intro f hf hb
    apply Submodule.disjoint_def.mp (ih (fun S hs => hr S (hs.trans (Nat.le_succ _)))) _ _ hb
    exact descend (fun S hs => hr S hs.le)
      ⟨hf,box_le_width _ (show (∅ : Finset ι).card ≤ q by simp) hb⟩

omit [Fintype X] in
private lemma factors (S : Finset ι) {u : ι → ℕ} {h : ι → X → F}
    (hu : (∑ i, u i) ≤ b) (hh : ∀ i, h i ∈ (A i).V (u i)) :
    (fun x : ι → X => ∏ i ∈ S, h i (x i)) ∈ gridLevel A b := by
  refine Submodule.subset_span ⟨fun i => if i ∈ S then u i else 0,
    fun i => if i ∈ S then h i else 1,?_,?_,?_⟩
  · exact (sum_le_sum (fun i _ => by split <;> omega)).trans hu
  · intro i; dsimp only; split
    · exact hh i
    · exact (A i).one
  · funext x
    simp [tensor,ite_apply,prod_ite_mem]

lemma grid_stable (hl : ∀ i, (A i).V d ≤ U)
    (hr : ∀ S : Finset ι, S.card ≤ q+1 → Regular U G S)
    (hj : j*w ≤ q*d) : (levels A w).Stable (idealSpace U G q) j := by
  intro a b f g hf hg hi hab
  have hd : a*w+b*w ≤ q*d := by rw [← Nat.add_mul]; exact (Nat.mul_le_mul_right _ hab).trans hj
  change f ∈ gridLevel A (a*w) at hf
  change g ∈ gridLevel A (b*w) at hg
  refine Submodule.span_induction (p := fun x _ => f*x ∈ idealSpace U G q) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨u,h,hu,hh,rfl⟩
    suffices ∀ S : Finset ι, f * (fun x => ∏ i ∈ S, h i (x i)) ∈ idealSpace U G q from
      this univ
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      change f * 1 ∈ _
      rwa [mul_one]
    | @insert i S hS ih =>
      refine descend (fun S hs => hr S hs.le)
        ⟨?_,grid_width hl hd (grid_mul hf (factors _ hu hh))⟩
      change f * _ ∈ idealSpace U G (q+1)
      convert gate_ideal (i := i) (h i) ih using 1
      funext x
      simp only [Pi.mul_apply,prod_insert hS,gate_apply]
      ring
  · simp
  · intro _ _ _ _ h h'; rw [mul_add]; exact Submodule.add_mem _ h h'
  · intro _ _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

end Ramsey.AdaptiveCode
