module
public import Ramsey.CellTerminal.Tests

/-! # Star misses force distinct roots and common neighbours -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellTerminal
open BinaryRamsey Local Local.Search CellTree CellDag CellLens
open Parity (K V Func V_mono mul_V one_V)

variable {m n : ℕ} {g : RG m} {L : Rows g n}
  {T R : Finset (Position m)} {H : Table m} {x : Assignment m}
  {c : Bool} {v : Position m → Vert m}

def Clear (H : Table m) (T : Finset (Position m)) (x : Assignment m) :=
  ∀ k, touches T k → ¬ applies H k x

/-- A failed scan excludes every forbidden pair incident with T. -/
theorem good_pair (h : Cached R L H) (ht : T ⊆ R) (hm : Clear H T x)
    (i : Pairs m) (hi : i.val.1 ∈ T ∨ i.val.2 ∈ T) :
    atName i.val.1 x ≠ atName i.val.2 x ∧
      edge g (atName i.val.1 x) (atName i.val.2 x) = x none := by
  have hn : ¬Bad g (x none) (readPair i x) := by
    intro hb
    have hr : i.val.1 ∈ R ∨ i.val.2 ∈ R := hi.imp (@ht _) (@ht _)
    obtain ⟨j,hj⟩ := h.2.2 i hr _ _ hb
    exact hm (i,j) hi hj
  exact ⟨fun he => hn (.inl he),by_contra fun he => hn (.inr he)⟩

theorem good_from_root (h : Cached R L H) (ht : T ⊆ R) (hm : Clear H T x)
    {i j : Position m} (hi : i ∈ T) (hne : i ≠ j) :
    atName i x ≠ atName j x ∧ edge g (atName i x) (atName j x) = x none := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact good_pair h ht hm ⟨(i,j),hl⟩ (.inl hi)
  · have hp : atName j x ≠ atName i x ∧ edge g (atName j x) (atName i x) = x none :=
      good_pair h ht hm ⟨(j,i),hl⟩ (.inr hi)
    exact ⟨hp.1.symm,by simpa only [edge,Bool.xor_comm (g (atName j x) (atName i x))] using hp.2⟩

theorem distinct_roots (h : Cached R L H) (ht : T ⊆ R) (hm : Clear H T x)
    (hc : x ∈ centre c T v) : (T.image v).card = T.card := by
  apply card_image_of_injOn
  intro i hi j hj he
  by_contra hn
  apply (good_from_root h ht hm hi hn).1
  rw [hc.2 _ hi,hc.2 _ hj,he]

theorem in_pool (h : Cached R L H) (ht : T ⊆ R) (hm : Clear H T x)
    (hc : x ∈ centre c T v) {j : Position m} (hj : j ∉ T) :
    atName j x ∈ pool g c T v := by
  rw [pool,ite_eq_left (distinct_roots h ht hm hc)]
  simp only [common,neighbours,mem_filter,mem_univ,true_and]
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  rw [← hc.2 i hi,← hc.1]
  exact good_from_root h ht hm hi (fun e => hj (e ▸ hi))

theorem residual_test (h : Cached R L H) (ht : T ⊆ R)
    {S : Set (Assignment m)} {I : Position m → Finset (Vert m)}
    (hc : S ⊆ centre c T v)
    (hm : ∀ x ∈ S, Clear H T x)
    (hi : ∀ i, Interp (CellDag.half m) (I i ∩ pool g c T v))
    (hs : ∀ x ∈ S, ∀ i, atName i x ∈ I i)
    (k : Entry m) (hk : ¬touches T k) : Testable S (applies H k) := by
  have hm' (j : Position m) (hj : j ∉ T) (x : Assignment m) (hx : x ∈ S) :
      atName j x ∈ I j ∩ pool g c T v :=
    mem_inter.mpr ⟨hs x hx j,in_pool h ht (hm x hx) (hc hx) hj⟩
  exact pair_test H k c (fun _ hx => (hc hx).1) (hi _) (hi _)
    (hm' _ (fun h => hk (.inl h))) (hm' _ (fun h => hk (.inr h)))

end Ramsey.CellTerminal
