module
public import Ramsey.CellRank.Basic

/-! # Fractional coverings by independent sets of evaluations -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag

variable {n d t L : ℕ} {S : Finset (Vert n)}

abbrev CopiesOf (S : Finset (Vert n)) (t : ℕ) := S × Fin t

/-- Every copy can take the evaluation vector in any of the L summands. -/
def slot (d L : ℕ) (e : CopiesOf S t × Fin L) : Fin L → Dual K (V (Fin n) d) :=
  Pi.single e.2 (evalAt d e.1.1.val)

def pointsOf (U : Finset (CopiesOf S t)) : Finset (Vert n) :=
  U.image (fun q => q.1.val)

theorem pointsOf_subset (U : Finset (CopiesOf S t)) : pointsOf U ⊆ S := by
  intro x hx
  obtain ⟨q,_,rfl⟩ := mem_image.mp hx
  exact q.1.property

theorem copies_le (U : Finset (CopiesOf S t)) : U.card ≤ t * (pointsOf U).card := by
  let p : CopiesOf S t → Fin t × Vert n := fun q => (q.2,q.1.val)
  have hi : Injective p := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)
  have hm : Set.MapsTo p U ↑((univ : Finset (Fin t)) ×ˢ pointsOf U) := by
    intro q hq
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hq⟩
  simpa using card_le_card_of_injOn p hm hi.injOn

theorem slot_rank (d L : ℕ) (U : Finset (CopiesOf S t)) :
    L * rk d (pointsOf U) ≤ dim K (slot d L) (fibres univ U) := by
  let W := Dual K (V (Fin n) d)
  let P := Submodule.span K (evalAt d '' (pointsOf U : Set (Vert n)))
  let Q := Submodule.span K (slot (S:=S) (t:=t) d L '' (fibres (univ : Finset (CopiesOf S t × Fin L)) U : Set _))
  let emb : (Fin L → P) →ₗ[K] (Fin L → W) :=
    LinearMap.piMap fun _ => P.subtype
  have hi : Injective emb := by
    intro z w h
    funext j
    exact Subtype.ext (congrFun h j)
  have hj (j : Fin L) : P ≤ Q.comap (LinearMap.single K (fun _ => W) j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact Submodule.subset_span ⟨(q,j),mem_fibres.mpr ⟨mem_univ _,hq⟩,rfl⟩
  have hsub : LinearMap.range emb ≤ Q := by
    rintro _ ⟨z,rfl⟩
    rw [← univ_sum_single (emb z)]
    exact Q.sum_mem (fun j _ => hj j (z j).property)
  let : Module.Free K P := Module.Free.of_divisionRing K P
  have h := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi_fintype,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at h
  exact h

theorem slot_hall (h : Density d t L S) : Hall K (slot (S:=S) (t:=t) d L) univ := by
  intro U
  exact (copies_le U).trans ((h _ (pointsOf_subset U)).trans (slot_rank d L U))

def colourClass (f : CopiesOf S t → Fin L) (j : Fin L) : Finset (Vert n) :=
  pointsOf (univ.filter fun q => f q = j)

theorem mem_colourClass {f : CopiesOf S t → Fin L} {j : Fin L} {x : Vert n} :
    x ∈ colourClass f j ↔ ∃ q, f q = j ∧ q.1.val = x := by
  simp [colourClass,pointsOf]

theorem interp_colourClass {f : CopiesOf S t → Fin L}
    (hi : LinearIndependent K (fun q => slot d L (q,f q))) (j : Fin L) :
    Interp d (colourClass f j) := by
  rw [← full,full_iff_independent]
  have hq (x : colourClass f j) : ∃ q, f q = j ∧ q.1.val = x.val :=
    mem_colourClass.mp x.property
  choose g hg he using hq
  have hinj : Injective g := by
    intro x y h
    apply Subtype.ext
    rw [← he x,h,he]
  apply LinearIndependent.of_comp
    (LinearMap.single K (fun _ : Fin L => Dual K (V (Fin n) d)) j)
  have heq : (LinearMap.single K (fun _ : Fin L => Dual K (V (Fin n) d)) j) ∘
      (fun x : colourClass f j => evalAt d x.val) =
      (fun q => slot d L (q,f q)) ∘ g := by
    funext x
    simp only [Function.comp_apply,slot,hg,he,LinearMap.single_apply]
  rw [heq]
  exact hi.comp g hinj

theorem multiplicity {f : CopiesOf S t → Fin L}
    (hi : LinearIndependent K (fun q => slot d L (q,f q))) (x : S) :
    (univ.filter fun j => x.val ∈ colourClass f j).card = t := by
  let g : Fin t → Fin L := fun i => f (x,i)
  have hg : Injective g := by
    intro i k h
    have he : slot d L ((x,i),f (x,i)) = slot d L ((x,k),f (x,k)) := by
      unfold g at h
      simp only [slot,h]
    exact congrArg Prod.snd (hi.injective he)
  have heq : (univ.filter fun j => x.val ∈ colourClass f j) = univ.image g := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_colourClass,mem_image]
    constructor
    · rintro ⟨⟨y,i⟩,hy,he⟩
      have : y = x := Subtype.ext he
      subst y
      exact ⟨i,hy⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(x,i),rfl,rfl⟩
  rw [heq,card_image_of_injective _ hg,card_univ,Fintype.card_fin]

/-- One can attain the requested multiplicity exactly, including when t = 0. -/
theorem exact_cover (h : Density d t L S) :
    ∃ I : Fin L → Finset (Vert n), (∀ j, I j ⊆ S ∧ Interp d (I j)) ∧
      ∀ x ∈ S, (univ.filter fun j => x ∈ I j).card = t := by
  obtain ⟨f,_,hf⟩ := (slot_hall h).representatives
  exact ⟨colourClass f,fun j => ⟨pointsOf_subset _,interp_colourClass hf j⟩,
    fun x hx => multiplicity hf ⟨x,hx⟩⟩

theorem fractional : FractionalGoal := by
  intro n d t L S _ _ h
  obtain ⟨I,hI,hc⟩ := exact_cover h
  exact ⟨I,hI,fun x hx => (hc x hx).ge⟩

end Ramsey.CellRank
