module
public import Ramsey.Local.Model

@[expose] public section

/-! # Seeing both colors on the support of a fixed word

A word on ordered pairs may count both orientations. We discard the
diagonal and keep a larger one of the two strict triangles.
-/
noncomputable section
open scoped Classical BigOperators
open Function Finset
namespace Ramsey.Local

variable {m : ℕ}

private theorem restrict_mass {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (c : Bool) :
    (𝔼 w : ι → Bool, flag (∀ i ∈ S, w i ≠ c)) = (1/2:ℝ)^S.card := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  let t : S → Bool := fun _ => !c
  calc
    _ = 𝔼 q : (S → Bool) × ({x // x ∉ S} → Bool), flag (q.1 = t) := by
      apply Fintype.expect_equiv e
      intro w
      apply congrArg flag
      rw [funext_iff]
      simp [e,t,Equiv.piEquivPiSubtypeProd,Subtype.forall]
      cases c <;> simp
    _ = 𝔼 w : S → Bool, flag (w = t) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe]
      rw [Fintype.sum_eq_single t (fun w hw => by simp [flag, hw])]
      simp [flag,one_div,inv_pow]

private theorem pair_ext {z w : Point m} (h : left z = left w) (h' : right z = right w) :
    z = w := by
  funext i
  cases i with
  | inl j => exact congrFun h j
  | inr j => exact congrFun h' j

private theorem triangle_mass {ι V : Type} [Fintype V] [LinearOrder V]
    (L R : ι → V) (hext : ∀ {z w}, L z = L w → R z = R w → z = w) (S : Finset ι)
    (c : Bool) (h : (∀ z ∈ S, L z < R z) ∨ (∀ z ∈ S, R z < L z)) :
    (𝔼 g : BitsGraph V, flag (∀ z ∈ S, L z = R z ∨ edge g (L z) (R z) ≠ c)) ≤ (1/2:ℝ)^S.card := by
  have hh : ∃ e : S → UpperPairs V, Injective e ∧
      ∀ g : BitsGraph V, (∀ z ∈ S, L z = R z ∨ edge g (L z) (R z) ≠ c) → ∀ p ∈ univ.image e, upperEdges g p ≠ c := by
    rcases h with h|h
    · refine ⟨fun z => ⟨(L z, R z),h z z.property⟩,?_,?_⟩
      · intro z w he
        exact Subtype.ext (hext (congrArg (fun v : UpperPairs V => v.val.1) he)
          (congrArg (fun v : UpperPairs V => v.val.2) he))
      · intro g hg p hp
        obtain ⟨z,_,rfl⟩ := mem_image.mp hp
        exact (hg z z.property).resolve_left (h z z.property).ne
    · refine ⟨fun z => ⟨(R z, L z),h z z.property⟩,?_,?_⟩
      · intro z w he
        exact Subtype.ext (hext (congrArg (fun v : UpperPairs V => v.val.2) he)
          (congrArg (fun v : UpperPairs V => v.val.1) he))
      · intro g hg p hp
        obtain ⟨z,_,rfl⟩ := mem_image.mp hp
        change edge g (R z) (L z) ≠ c
        rw [edge,Bool.xor_comm]
        exact (hg z z.property).resolve_left (h z z.property).ne'
  obtain ⟨e,he,h⟩ := hh
  let P := fun w : UpperPairs V → Bool => flag (∀ p ∈ univ.image e, w p ≠ c)
  calc
    _ ≤ 𝔼 g : BitsGraph V, P (upperEdges g) :=
      expect_le_expect fun g _ => flag_mono (h g)
    _ = 𝔼 w, P w := expect_upperEdges P
    _ = _ := by
      rw [show (𝔼 w, P w) = _ from restrict_mass (univ.image e) c,
        card_image_of_injective _ he,card_univ,Fintype.card_coe]

private theorem pair_mass {ι V : Type} [Fintype V] [LinearOrder V]
    (L R : ι → V) (hext : ∀ {z w}, L z = L w → R z = R w → z = w)
    (S : Finset ι) (c : Bool) {b : ℕ} (hs : Fintype.card V + 2*b ≤ S.card) :
    (𝔼 g : BitsGraph V, flag (∀ z ∈ S, L z = R z ∨ edge g (L z) (R z) ≠ c)) ≤
      (1/2:ℝ)^b := by
  let D := S.filter (fun z => L z = R z)
  let A := S.filter (fun z => L z < R z)
  let B := S.filter (fun z => R z < L z)
  have hD : D.card ≤ Fintype.card V := by
    have hinj : Set.InjOn L (D : Set ι) := by
      intro z hz w hw h
      exact hext h (((mem_filter.mp hz).2.symm.trans h).trans (mem_filter.mp hw).2)
    exact (card_image_of_injOn hinj).symm.le.trans (card_le_univ _)
  have hS : S.card ≤ D.card + (A.card + B.card) := by
    have hu : S ⊆ D ∪ (A ∪ B) := by
      intro z hz
      rcases lt_trichotomy (L z) (R z) with h|h|h <;> simp [D,A,B,hz,h]
    exact (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have hT : ∃ T ⊆ S, b ≤ T.card ∧
      ((∀ z ∈ T, L z < R z) ∨ (∀ z ∈ T, R z < L z)) := by
    by_cases h : b ≤ A.card
    · exact ⟨A,filter_subset _ _,h,.inl fun _ hz => (mem_filter.mp hz).2⟩
    · exact ⟨B,filter_subset _ _,by omega,.inr fun _ hz => (mem_filter.mp hz).2⟩
  obtain ⟨T,hT,hb,ht⟩ := hT
  refine le_trans ?_ ((triangle_mass L R hext T c ht).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb))
  exact expect_le_expect fun _ _ => flag_mono fun h z hz => h z (hT hz)

theorem color_mass (f : Point m → ZMod 2) (c : Bool) {b : ℕ}
    (hs : 2^m + 2*b ≤ Fintype.card {x // f x ≠ 0}) :
    (𝔼 g : RG m, flag (∀ z, f z ≠ 0 → Bad g c z)) ≤ (1/2:ℝ)^b := by
  let _ := (Fintype.equivFin (Vert m)).linearOrder
  let S := univ.filter (fun x => f x ≠ 0)
  have h : Fintype.card (Vert m) + 2*b ≤ S.card := by
    simpa only [Vert,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      S,Fintype.card_subtype] using hs
  refine le_trans ?_ (pair_mass left right pair_ext S c h)
  exact expect_le_expect fun _ _ => flag_mono fun h z hz => h z (mem_filter.mp hz).2

end Ramsey.Local
