module
public import Ramsey.CoreTree.Tests

/-! # Search on an arbitrary set of position pairs

The common diagonal scan precedes the selector. The selected branch then
checks all pairs for off-diagonal violations, without paying for a second
copy of any diagonal label.
-/

@[expose] public section
noncomputable section
open Finset Function BinaryRamsey MvPolynomial
open scoped Classical BigOperators
namespace Ramsey.CoreTree
open Local Local.Search

variable {I : Type} [Fintype I] {m d : ℕ} {g : RG m} {p : I → Pairs m}

def Exhausts (g : RG m) (p : I → Pairs m) : Prop :=
  ∀ x : Assignment m, ∃ i, Bad g (x none) (readPair (p i) x)

theorem off_branch (hp : Pieces g d) (hd : 1 ≤ d) (hc : Exhausts g p)
    (c : Bool) {S : Set (Assignment m)} (hs : ∀ x ∈ S, x none = c)
    (hne : ∀ i, ∀ x ∈ S, readPair (p i) x ∉ diag m) :
    Tree (axioms g) d S (Fintype.card I * (off g c).card) := by
  rw [← Nat.zero_add (Fintype.card I * _), ← card_univ]
  apply Tree.scan _ (fun i => readPair (p i)) (fun i => separates hd (p i))
  · intro i
    apply pair_leaf
    intro z hz x hx
    exact .inr (by rw [hs x hx]; exact (mem_filter.mp hz).2.2)
  · exact fun i z hz => off_test hp (p i) c (hne i) z hz
  · intro T ht hw
    apply Tree.empty
    rintro ⟨x,hx⟩
    obtain ⟨i,hbad⟩ := hc x
    have hi : left (readPair (p i) x) ≠ right (readPair (p i) x) :=
      fun he => hne i x (ht hx) (mem_filter.mpr ⟨mem_univ _,he⟩)
    rw [hs x (ht hx)] at hbad
    exact hw i (mem_univ _) x hx (mem_filter.mpr ⟨mem_univ _,hi,hbad.resolve_left hi⟩)

theorem scan (hp : Pieces g d) (hm : m ≤ d) (hd : 1 ≤ d) (hc : Exhausts g p) :
    Tree (axioms g) d Set.univ (Fintype.card I * (2^m)^2) := by
  rw [← label_count g, Nat.mul_add, Nat.mul_add, ← card_univ]
  apply Tree.scan _ (fun i => readPair (p i)) (fun i => separates hd (p i))
  · intro i
    exact pair_leaf _ fun z hz _ _ => .inl (mem_filter.mp hz).2
  · intro i z hz
    exact ⟨fun w => w ∈ diag m, hz, diagonal_test (p i) hm, fun _ _ hw => hw⟩
  · intro T _ ht
    rw [card_univ]
    apply Tree.split_on (fun x => x none = true)
    · refine ⟨X none, by simpa using hd, ?_⟩
      intro x
      cases e : x none <;> simp [booleanEval,e]
    · apply off_branch hp hd hc false
      · exact fun _ hx => Bool.eq_false_iff.mpr hx.2
      · exact fun i x hx => ht i (mem_univ _) x hx.1
    · apply off_branch hp hd hc true
      · exact fun _ hx => hx.2
      · exact fun i x hx => ht i (mem_univ _) x hx.1

end Ramsey.CoreTree
