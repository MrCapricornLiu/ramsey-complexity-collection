module
public import Ramsey.Exposure.Projection

/-! # Transport of ordered sets to the canonical tuple -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n h : ℕ} {J S : Site n}

theorem nu_image (v : Fin n → Addr h) (e : Fin t ↪o Fin n) (T : Site t) :
    nullity v (T.image e) = nullity (v ∘ e) T := by
  unfold nullity
  rw [card_image_of_injOn e.injective.injOn,coe_image,Set.image_image]
  rfl

theorem prefix_mem {I : Type} [LinearOrder I] {A B : Finset I} :
    A ∈ prefixes B ↔ A ⊆ B ∧ ∀ i ∈ A, ∀ j ∈ B, j < i → j ∈ A := by
  unfold prefixes
  rw [mem_filter,mem_powerset]

theorem Z_image (x : Labels (Fin n) t r) (e : Fin t ↪o Fin n) (T : Site t) :
    Z x (T.image e) ≤ Z (x ∘ e) T := by
  apply sum_le_sum
  intro l _
  apply Finset.sup_le
  intro P hP
  obtain ⟨hs,hp⟩ := prefix_mem.mp hP
  let A := T.filter fun i => e i ∈ P
  have ha : A ∈ prefixes T := by
    refine prefix_mem.mpr ⟨filter_subset _ _,?_⟩
    intro i hi j hj hji
    exact mem_filter.mpr ⟨hj,hp _ (mem_filter.mp hi).2 _ (mem_image_of_mem _ hj)
      (e.strictMono hji)⟩
  have he : A.image e = P := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hi).2
    intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hj)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hj⟩)
  apply le_trans _ (Finset.le_sup (f:=fun Q => nullity (row (x ∘ e) l) Q +
    nullity (col (x ∘ e) l) (T \ Q)) ha)
  rw [← he,← image_sdiff _ _ e.injective,nu_image,nu_image]
  exact le_rfl

theorem weight_image (x : Labels (Fin n) t r) (e : Fin t ↪o Fin n) (T : Site t) :
    weight (T.image e) x ≤ weight T (x ∘ e) := by
  apply mul_le_mul _ _ (nn _) (mark_nonneg _)
  · apply mark_mono
    rintro ⟨hf,hr⟩
    constructor
    · intro l i hi j hj hij
      exact hf _ _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) (e.strictMono hij)
    unfold regular at hr
    simp_rw [nu_image] at hr
    exact hr
  · apply mono
    gcongr
    exact Z_image x e T

/-- Every actual conditional expectation is bounded by the local sum.
Only this direction of transport of the cuts is needed. -/
theorem transfer (ht : 2 ≤ t) (hs : S.card = t) (hj : J ⊆ S) (x : Labels (Fin n) t r) :
    condAvg J x (weight S) ≤ L J x := by
  have := label_ne ht r
  let e := S.orderEmbOfFin hs
  have he : univ.image e = S := image_orderEmbOfFin_univ S hs
  have each (i : J) : ∃ a, e a = i.val :=
    (mem_image.mp (show i.val ∈ univ.image e by rw [he]; exact hj i.property)).imp
      (fun _ h => h.2)
  choose σ hσ using each
  let f : J ↪ Fin t := ⟨σ,fun i j h =>
    Subtype.ext ((hσ i).symm.trans ((congrArg e h).trans (hσ j)))⟩
  have fix (y : Labels (Fin n) t r) :
      pin J x y ∘ e = fill f x (y ∘ e) := by
    funext z
    by_cases hz : ∃ i, f i = z
    · obtain ⟨i,rfl⟩ := hz
      rw [placed,comp_apply,show e (f i) = i.val from hσ i,pinned i.property]
    have h : e z ∉ J := fun a => hz ⟨⟨e z,a⟩,e.injective (hσ _)⟩
    rw [open_slot _ _ _ hz,comp_apply,fresh h]
    rfl
  apply le_trans _ (part_le f x)
  unfold part
  unfold condAvg
  rw [← avg_restrict (⟨e,e.injective⟩ : Fin t ↪ Fin n)
    (fun y => weight univ (fill f x y))]
  apply expect_le_expect
  intro y _
  have ht' := weight_image (pin J x y) e univ
  rw [he,fix] at ht'
  exact ht'

end Ramsey.Exposure
