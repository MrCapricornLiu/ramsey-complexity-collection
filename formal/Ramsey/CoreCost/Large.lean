module
public import Ramsey.CoreCost.Capacity
public import Ramsey.CoreCost.Projection

/-! # Uniform projection bound for large prescribed sets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I V : Type} [Fintype I] [Fintype V]

abbrev Code (I : Type) [Fintype I] := I → Fin (Fintype.card I+1)

def read (u : Code I) (i : I) := (u i).val

theorem encode {T : Finset I} {π : I → ℕ} (hπ : OrderOn T π) : ∃ u : Code I, read u = π :=
  ⟨fun i => ⟨π i,lt_of_lt_of_le (hπ.2 i) (Nat.add_le_add_right (card_le_univ T) _)⟩,rfl⟩

omit [Fintype V] in
theorem allocated {X : Finset (I → V)} {f : (I → V) → ℝ}
    {good : (I → V) → Code I → Prop}
    (h : ∀ x ∈ X, ∃ u, good x u)
    {K : ℝ} (hK : ∀ Y ⊆ X, ∀ u : Code I, (∀ x ∈ Y, good x u) → (∑ x ∈ Y, f x) ≤ K) :
    (∑ x ∈ X, f x) ≤ ((Fintype.card I:ℝ) + 1)^Fintype.card I * K := by
  have hall (x : I → V) : ∃ u, x ∈ X → good x u := by
    by_cases hx : x ∈ X
    · obtain ⟨u,hu⟩ := h x hx; exact ⟨u,fun _ => hu⟩
    exact ⟨fun _ => 0,fun h' => (hx h').elim⟩
  choose c hc using hall
  rw [← sum_fiberwise X c]
  have hu : (∑ _u : Code I, K) = ((Fintype.card I:ℝ) + 1)^Fintype.card I * K := by
    simp [nsmul_eq_mul,Code]
  rw [← hu]
  apply sum_le_sum
  intro u _
  apply hK _ (filter_subset _ _) u
  intro x hx
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  exact hc x hx'

theorem large : LargeGoal := by
  intro I V _ _ q W B w Z m C hd hc F P z E hm hz hP hF hB hn S a
  rw [proj_on]
  let Y := fibre w S a
  let L := z * S.card + 2*E
  let goal := fun (x : I → V) (u : Code I) =>
    Set.InjOn (read u) ↑(Sᶜ) ∧ mass (sample B x) S +
      excess (sample B x) m S Sᶜ (read u) + mass F S ≤ L
  have hall (x : I → V) (hx : x ∈ Y) : ∃ u, goal x u := by
    have hw := (in_fibre.mp hx).2
    let D : I → I → ℝ := fun i j => 2 * P i j
    have hd' (U : Finset I) : mass D U ≤ z * U.card := by
      unfold D mass
      simp only [← mul_sum]
      specialize hP U
      unfold mass at hP
      linarith
    obtain ⟨π,hπ,h⟩ := result I _ F D P P (hd.ok _ hw).1 m z E S Sᶜ hm
      disjoint_compl_right hz hd' (hB _ hw) hF (fun _ _ => le_rfl)
        (fun i j => by rw [← two_mul])
    obtain ⟨u,rfl⟩ := encode hπ
    exact ⟨u,hπ.1,by unfold L; linarith⟩
  apply allocated hall
  intro X hs u h
  rcases X.eq_empty_or_nonempty with he|he
  · subst X
    rw [sum_empty]
    have hp : 0 ≤ ∏ i ∈ S, q i (a i) := prod_nonneg fun _ _ => hd.init _ _
    have hz := hd.coeff
    positivity
  obtain ⟨x,hx⟩ := he
  refine volume (m:=m) hd hc hs (h _ hx).1 ?_ _ _ (fun y hy => (h _ hy).2)
  intro y hy i hi
  exact hn y (in_fibre.mp (hs hy)).2 i _ (before_ne disjoint_compl_right _ hi)

end Ramsey.CoreCost
