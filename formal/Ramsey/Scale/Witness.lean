module
public import Ramsey.Scale.Challenge
public import Ramsey.Scale.Links

/-! # A single monomial obstruction in every characteristic -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale

set_option synthInstance.maxSize 1024
variable {b k t : ℕ} {i : Fin k} {p : Fin t → Fin k}


def fill (A : Finset (Fin b)) (x : {j // j ∉ A} → Bool) : Vert b :=
  fun j => if h : j ∈ A then true else x ⟨j,h⟩

theorem fill_inj (A : Finset (Fin b)) : Injective (fill A) := by
  intro x y h
  funext j
  simpa [fill,j.property] using congrFun h j.val

theorem represent {A : Finset (Fin b)} {F : Type} [Field F] {x : Vert b}
    (h : bitMon F A x ≠ 0) : ∃ u, fill A u = x := by
  refine ⟨fun j => x j.val,?_⟩
  funext j
  by_cases hj : j ∈ A
  · have hx : x j = true := by
      by_contra h'
      apply h
      exact prod_eq_zero hj (ite_eq_right h')
    simp [fill,hj,hx]
  · simp [fill,hj]

def outer (p : Fin t → Fin k) (z : Vert b) (u : Fin t) := (p u,z)
def inner (i : Fin k) (A : Finset (Fin b)) (x : {j // j ∉ A} → Bool) := (i,fill A x)

def full (g : BitsGraph (Fin k × Vert b)) :=
  sampled (alwaysOn (Fin k)) (restrictRows Prod.mk g)

theorem obstruction (hp : Injective p) (hi : ∀ j, p j ≠ i)
    (ht : t+1 ≤ b/8) (A : Finset (Fin b)) (ha : A.card ≤ b/32) (z : Vert b)
    (g : BitsGraph (Fin k × Vert b)) (h : blocked (outer p z) (inner i A) g) :
    Fails (full g) := by
  let S := univ.image p
  have hS (j : Fin t) : p j ∈ S := mem_image_of_mem p (mem_univ j)
  have hout : i ∉ S := by
    intro he
    obtain ⟨j,_,hj⟩ := mem_image.mp he
    exact hi j hj
  have hs : (insert i S).card ≤ b/8 := by
    simpa [S,card_insert_of_notMem hout,card_image_of_injective _ hp] using
      (show S.card + 1 ≤ b/8 by simpa [S,card_image_of_injective _ hp])
  have ne (u v : Bool) : u ≠ v ↔ xor u v = true := by decide +revert
  intro F _ hr
  let f : Arr (Fin k) (Vert b) F :=
    fun x => if ∀ j, x (p j) = z then bitMon F A (x i) else 0
  have hl : f ∈ low (rm F (b/32)) i := by
    intro x
    have het (v j) : update x i v (p j) = x (p j) := update_of_ne (hi j) _ _
    by_cases hfix : ∀ j, x (p j) = z
    · simp only [f,het,hfix,implies_true,↓reduceIte,update_self]
      exact Submodule.subset_span ⟨A,ha,rfl⟩
    · simp only [f,het,ite_eq_right hfix]
      exact Submodule.zero_mem _
  have hv : f ∈ vanish F ((full g).K (insert i S)) := by
    intro x hx
    unfold f
    split
    · rename_i hfix
      by_contra hne
      obtain ⟨u,hu⟩ := represent hne
      apply h.2 u
      intro j
      have hh := (ne _ _).mp (hx.2 (p j) (mem_insert_of_mem (hS j)) i (mem_insert_self _ _) (hi j))
      simpa [edge,outer,inner,hu,hfix,restrictRows] using hh
    rfl
  have hd := hr _ hs i (mem_insert_self _ _) ∅ (empty_subset _) (show f ∈ _ ⊓ _ from
    ⟨hl,(show vanish F ((full g).K (insert i S)) ≤ _ from le_sup_left) hv⟩)
  have hv' : f ∈ vanish F ((full g).K S) := by simpa [lows,erase_insert hout] using hd
  let x := update (fun _ : Fin k => z) i (fun _ => true)
  have he (j : Fin t) : x (p j) = z := update_of_ne (hi j) _ _
  have hx : (full g).K S x := by
    refine ⟨fun _ _ => trivial,?_⟩
    intro v hv w hw hvw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨l,_,rfl⟩ := mem_image.mp hw
    apply (ne _ _).mpr
    simpa [edge,outer,restrictRows,he] using h.1.2 j l (fun h' => hvw (congrArg p h'))
  have hzero := hv' x hx
  have hxi : x i = fun _ => true := update_self _ _ _
  simp [f,he,hxi,bitMon] at hzero

end Ramsey.Scale
