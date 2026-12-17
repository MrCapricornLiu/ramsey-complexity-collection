module
public import Ramsey.TreeUpper.Budget

/-! # Classifying exceptional names by a binary trie -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.TreeUpper
open Palette Palette.Maximum TreeProfile BinaryRamsey.Branch
open BinaryRamsey (Vertex Position)

variable {m N : ℕ} {G : SimpleGraph (Vertex m)}
    {S : Finset (Variable m)} {a : Assignment m}

def slot (E : Finset (Vertex m)) (x : Vertex m) : Option (Vertex m) :=
  if x ∈ E then some x else none

def cut {α : Type} (s : Finset α) (f : α → Bool) (v : Bool) := s.filter fun x => f x = v

theorem cut_card {α : Type} (s : Finset α) (f : α → Bool) :
    (cut s f false).card + (cut s f true).card = s.card := by
  simpa only [cut,Bool.not_eq_false] using card_filter_add_card_filter_not (s:=s) (fun x => f x = false)

theorem slot_cut (E : Finset (Vertex m)) (r : Fin m) (v : Bool) {x : Vertex m}
    (h : x r = v) : slot (cut E (fun z => z r) v) x = slot E x := by
  simp [slot,cut,h]

def Read (E : Finset (Vertex m)) (i : Position m)
    (S : Finset (Variable m)) (a : Assignment m) : Prop :=
  ∀ b, Fits S a b → slot E (label b i) = slot E (label a i)

/-- Only the still possible exceptional names in L pay for another bit.
With R free coordinates the row has at most 1 + |R| |L| leaves. -/
theorem one_row (E : Finset (Vertex m)) (i : Position m) (R : Finset (Fin m))
    (L : Finset (Vertex m)) (hR : ∀ r, r ∈ R ↔ (i,r) ∉ S)
    (hL : ∀ b, Fits S a b → label b i ∈ E → label b i ∈ L)
    (next : ∀ T b, (∀ c, Fits T b c → Fits S a c) → Read E i T b → Budget G T b N) :
    Budget G S a ((1+R.card*L.card)*N) := by
  induction R using Finset.induction_on generalizing L S a with
  | empty =>
    simp only [card_empty,zero_mul,add_zero,one_mul]
    refine next S a (fun _ h => h) ?_
    intro b hb
    apply congrArg (slot E)
    funext r
    exact hb (i,r) (by simpa using (hR r).not.mp (notMem_empty _))
  | @insert r R hr ih =>
    by_cases h : L = ∅
    · subst L
      simp only [card_empty,mul_zero,add_zero,one_mul]
      refine next S a (fun _ h => h) ?_
      have ordinary (b) (hb : Fits S a b) : label b i ∉ E := fun e => notMem_empty _ (hL b hb e)
      intro b hb
      simp only [slot,ite_eq_right (ordinary b hb),ite_eq_right (ordinary a (fun _ _ => rfl))]
    let f := fun x : Vertex m => x r
    have hz := (hR r).mp (mem_insert_self _ _)
    have child (v : Bool) : Budget G (insert (i,r) S) (update a (i,r) v)
        ((1+R.card*(cut L f v).card)*N) := by
      refine ih _ ?_ ?_ ?_
      · intro u
        by_cases e : u = r
        · simp [e,hr]
        have hu := hR u
        simpa [e] using hu
      · intro b hb e
        refine mem_filter.mpr ⟨hL b (hb.parent hz) e,?_⟩
        exact (hb (i,r) (mem_insert_self _ _)).trans (update_self _ _ _)
      intro T b hsub hread
      exact next T b (fun c hc => (hsub c hc).parent hz) hread
    refine (Budget.split hz (child false) (child true)).mono ?_
    rw [← add_mul]
    apply Nat.mul_le_mul_right
    rw [add_add_add_comm,← Nat.mul_add,cut_card,card_insert_of_notMem hr,Nat.succ_mul]
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    omega

theorem classify (E : Finset (Vertex m)) (i : Position m)
    (next : ∀ T b, (∀ c, Fits T b c → Fits S a c) → Read E i T b → Budget G T b N) :
    Budget G S a ((1+m*E.card)*N) := by
  let R := univ.filter fun r => (i,r) ∉ S
  have hr : R.card ≤ m := by simpa using card_le_univ R
  exact (one_row E i R E (by simp [R]) (fun _ _ h => h) next).mono
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _))

end Ramsey.TreeUpper
