module
public import Ramsey.CellRank.Restriction

/-! # Standard monomials of punctured Reed–Muller spaces -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag

variable {n : ℕ}

/-- Greedy rank formula on an initial segment of a finite ordered family. -/
theorem greedy_rank {ι W α : Type} [LinearOrder α] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (v : ι → W) (key : ι → α) (hi : Injective key)
    (A : Finset ι) (ha : ∀ x ∈ A, ∀ y, key y < key x → y ∈ A) :
    dim K v A = (A.filter fun x =>
      v x ∉ Submodule.span K (v '' {y | key y < key x})).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|h
    · simp [dim]
    obtain ⟨x,hx,hmax⟩ := A.exists_max_image key h
    have eq : (↑(A.erase x) : Set ι) = {y | key y < key x} := by
      ext y
      rw [mem_coe,mem_erase,Set.mem_ofPred]
      constructor
      · rintro ⟨hn,hy⟩
        exact lt_of_le_of_ne (hmax _ hy) (fun e => hn (hi e))
      · intro hy
        exact ⟨fun e => hy.ne (congrArg key e),ha _ hx _ hy⟩
    have h' : ∀ z ∈ A.erase x, ∀ y, key y < key z → y ∈ A.erase x := by
      intro z hz y hy
      rw [← mem_coe,eq] at hz ⊢
      exact lt_trans hy hz
    have hrec := ih _ (erase_ssubset hx) h'
    let p := fun i => v i ∉ Submodule.span K (v '' {y | key y < key i})
    change dim K v A = (A.filter p).card
    conv => lhs; arg 3; rw [← insert_erase hx]
    conv => rhs; arg 1; arg 2; rw [← insert_erase hx]
    rw [dim,coe_insert,Set.image_insert_eq,filter_insert]
    by_cases hp : p x
    · have hnew : v x ∉ Submodule.span K (v '' (A.erase x : Set ι)) := by
        rw [eq]
        exact hp
      rw [ite_eq_left hp,card_insert_of_notMem (by simp),Submodule.span_insert,sup_comm,
        Submodule.finrank_sup_span_singleton hnew]
      exact congrArg (· + 1) hrec
    · have hold : v x ∈ Submodule.span K (v '' (A.erase x : Set ι)) := by
        rw [eq]
        exact not_not.mp hp
      rw [ite_eq_right hp,Submodule.span_insert_eq_span hold]
      exact hrec

def degreeOrder (S : Finset (Fin n)) : ℕ ×ₗ Colex (Finset (Fin n)) :=
  toLex (S.card,toColex S)

theorem degreeOrder_injective : Injective (@degreeOrder n) := by
  intro S U h
  exact toColex.injective (congrArg Prod.snd (toLex.injective h))

theorem degreeOrder_lt {S U : Finset (Fin n)} :
    degreeOrder S < degreeOrder U ↔
    S.card < U.card ∨ S.card = U.card ∧ toColex S < toColex U :=
  Prod.Lex.toLex_lt_toLex

theorem degreeOrder_card {S U : Finset (Fin n)}
    (h : degreeOrder S < degreeOrder U) : S.card ≤ U.card := by
  rcases degreeOrder_lt.mp h with h|⟨h,_⟩
  · exact h.le
  · exact h.le

theorem degreeOrder_union {S U B : Finset (Fin n)}
    (h : degreeOrder S < degreeOrder U) (hb : Disjoint U B) :
    degreeOrder (S ∪ B) < degreeOrder (U ∪ B) := by
  rw [degreeOrder_lt,card_union_of_disjoint hb]
  have hc := card_union_le S B
  rcases degreeOrder_lt.mp h with hc'|⟨hc',h'⟩
  · left
    omega
  by_cases hs : Disjoint S B
  · right
    refine ⟨by rw [card_union_of_disjoint hs,hc'],?_⟩
    rw [← Finset.Colex.toColex_sdiff_lt_toColex_sdiff
      (subset_union_right (s₁:=S) (s₂:=B)) (subset_union_right (s₁:=U) (s₂:=B)),
      union_sdiff_cancel_right hs,union_sdiff_cancel_right hb]
    exact h'
  · have hne := mt card_union_eq_card_add_card.mp hs
    left
    omega

/-- Fix the order once, so truncating by degree works for all cutoffs. -/
def standard (T : Finset (Vert n)) : Finset (Finset (Fin n)) :=
  univ.filter fun S => mon T S ∉ Submodule.span K (mon T '' {U | degreeOrder U < degreeOrder S})

theorem mem_standard {T : Finset (Vert n)} {S : Finset (Fin n)} :
    S ∈ standard T ↔
      mon T S ∉ Submodule.span K (mon T '' {U | degreeOrder U < degreeOrder S}) := by
  simp [standard]

theorem standard_lower (T : Finset (Vert n)) : IsLowerSet (standard T : Set (Finset (Fin n))) := by
  intro S U hsub hS
  change U ⊆ S at hsub
  rw [mem_coe,mem_standard] at hS ⊢
  intro h
  apply hS
  let B := S \ U
  let P := Submodule.span K (mon T '' {W | degreeOrder W < degreeOrder S})
  have hb : Disjoint U B := by
    exact Finset.disjoint_left.mpr (fun _ hu hx => (mem_sdiff.mp hx).2 hu)
  have he : U ∪ B = S := union_sdiff_of_subset hsub
  suffices hm : mon T U * mon T B ∈ P by
    rwa [mon_mul,he] at hm
  refine Submodule.span_induction (p := fun f _ => f * mon T B ∈ P) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨W,hw,rfl⟩
    rw [mon_mul]
    have hlt := degreeOrder_union hw hb
    rw [he] at hlt
    exact Submodule.subset_span ⟨_,hlt,rfl⟩
  · rw [zero_mul]
    exact P.zero_mem
  · intro f g _ _ hf hg
    rw [add_mul]
    exact P.add_mem hf hg
  · intro a f _ hf
    rw [smul_mul_assoc]
    exact P.smul_mem a hf

def through (d : ℕ) (A : Finset (Finset (Fin n))) := A.filter (fun S => S.card ≤ d)

theorem rk_standard (d : ℕ) (T : Finset (Vert n)) :
    rk d T = (through d (standard T)).card := by
  let A := through d (univ : Finset (Finset (Fin n)))
  have ha : ∀ S ∈ A, ∀ U, degreeOrder U < degreeOrder S → U ∈ A := by
    intro S hs U h
    exact mem_filter.mpr ⟨mem_univ _,(degreeOrder_card h).trans (mem_filter.mp hs).2⟩
  have he : (A : Set (Finset (Fin n))) = {S | S.card ≤ d} := by
    ext S
    simp [A,through]
  have hilbert := greedy_rank (mon T) degreeOrder degreeOrder_injective A ha
  rw [dim,he] at hilbert
  rw [rk_filtration,filtration,hilbert]
  congr 1
  ext S
  simp only [A,through,mem_filter,mem_standard,mem_univ,true_and]
  exact and_comm

theorem card_standard (T : Finset (Vert n)) : (standard T).card = T.card := by
  have he : through n (standard T) = standard T := by
    apply filter_true_of_mem
    intro S _
    simpa using card_le_univ S
  rw [← he,← rk_standard,rk_all]

end Ramsey.CellRank
