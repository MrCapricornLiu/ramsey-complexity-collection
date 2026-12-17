module
public import Ramsey.ReserveJanson.Count
public import Ramsey.ReserveJanson.Read

/-! # Writing a forbidden table and recovering candidates from the paid cells

A candidate needs a stored zero at every nonreserved position pair. Full seed
consistency is unnecessary in the decoder. It is used to put the support of
the constructed distribution inside this candidate family.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} {k q L : ℕ}

namespace Register

def write (L : ℕ) (h : Frame V k q) (R : Forbidden k V) : Register V k q L :=
  ⟨h, fun t => decide (R t.1.1.1 t.1.1.2
    (Frame.bucket h t.1.1.1 t.1.2.1) (Frame.bucket h t.1.1.2 t.1.2.2))⟩

def Candidate (a : Register V k q L) (x : Tuple k q) : Prop :=
  ∀ i j, i < j → (i,j) ∉ Frame.pairs a.1 →
    ∃ h : ((i,j),x i,x j) ∈ cells (Frame.detail V k q L) a.1, a.2 ⟨_,h⟩ = false

abbrev Candidates (a : Register V k q L) := {x : Tuple k q // Candidate a x}

def bits [DecidableEq V] (a : Register V k q L) (x : Candidates a) : Finset (V × V) :=
  reserved (Frame.pairs a.1) (slot (Frame.bucket a.1)) id x.val

def reader (a : Register V k q L) : BitsGraph V ≃ (V × V → Bool) :=
  readBits (Frame.bucket a.1) (Frame.pairs a.1) (Frame.colour a.1)

end Register

variable {e : Fin k → Fin q → V} {F : Finset (Index k)} {K : Fin k → Finset (Index k)}
    {active : Fin k → Fin q → Prop} {code : Fin k → Fin q → Token k L}
    {G : Finset (Token k L)} {w : Token k L → Tuple k q → ℝ}
    {R : Forbidden k V} {c : Bool}

namespace Placement

def record (h : Placement e F K active code) (R : Forbidden k V) (c : Bool) :
    Register V k q L :=
  Register.write L (Frame.pack e F c K active code h.fits) R

/-- Every pair of active, seed-consistent labels has a paid cell outside F. -/
theorem paid (h : Placement e F K active code) (c : Bool) {i j : Fin k}
    (hij : i < j) (hn : (i,j) ∉ F) {x : Tuple k q} (ha : ∀ l, active l (x l))
    {z : Token k L} (hz : ∀ l, ∀ t ∈ K l, z t = code l (x l) t) :
    Frame.detail V k q L (Frame.pack e F c K active code h.fits) (i,j) (x i) (x j) := by
  let b := Frame.pack e F c K active code h.fits
  have hs : ∃ t, Frame.usable L b (i,j) t := by
    obtain ⟨t,hi,hj⟩ := h.common i j hij hn
    refine ⟨t,hij,hn,hi,hj,?_⟩
    intro u
    refine le_trans (Nat.mul_le_mul_left L (card_le_card ?_)) (h.balanced i t hi u)
    intro a hmem
    have he : Frame.entry L b i a t = some u := (mem_filter.mp hmem).2
    unfold b at he
    rw [Frame.entry_pack e F c K active code h.fits i a hi] at he
    by_cases hx : active i a
    · rw [ite_eq_left hx] at he
      exact mem_filter.mpr ⟨mem_univ _, hx, Option.some.inj he⟩
    simp [hx] at he
  let t := Classical.choose hs
  have hi : t ∈ K i := (Classical.choose_spec hs).2.2.1
  have hj : t ∈ K j := (Classical.choose_spec hs).2.2.2.1
  have ht : Frame.select L b (i,j) = some t := dite_eq_left hs
  have he (l : Fin k) (hl : t ∈ K l) : Frame.entry L b l (x l) t = some (z t) := by
    unfold b
    rw [Frame.entry_pack e F c K active code h.fits l (x l) hl, ite_eq_left (ha l), hz l t hl]
  refine ⟨z t, ?_, ?_⟩
  · change (Frame.select L b (i,j)).bind (Frame.entry L b i (x i)) = _
    rw [ht, Option.bind_some, he i hi]
  change (Frame.select L b (i,j)).bind (Frame.entry L b j (x j)) = _
  rw [ht, Option.bind_some, he j hj]

theorem candidate (h : Placement e F K active code) (c : Bool)
    (hs : Seeded F id K code G w) (ha : Avoids R e F active G w)
    {z : Token k L} (hz : z ∈ G) {x : Tuple k q} (hx : 0 < w z x) :
    Register.Candidate (h.record R c) x := by
  obtain ⟨hact,hr⟩ := ha z hz x hx
  intro i j hij hn
  have hp := h.paid c hij hn hact (hs.pins z hz x hx)
  refine ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, ?_⟩
  exact decide_eq_false_iff_not.mpr (hr i j hij hn)

/-- A hit would give an injective tuple escaping the proposed cover. -/
theorem miss [DecidableEq V] (h : Placement e F K active code)
    {g : BitsGraph V} (ho : Opposite (edge g) c R) (hc : Covers R) :
    Miss (Register.bits (h.record R c)) (Register.reader (h.record R c) g) := by
  rintro ⟨x,hx⟩
  let u (i : Fin k) := e i (x.val i)
  have hu : Injective u := by
    intro i j he
    have hpair : (i,x.val i) = (j,x.val j) := h.buckets he
    exact (Prod.mk.inj hpair).1
  obtain ⟨i,j,hij,hr⟩ := hc u hu
  by_cases hp : (i,j) ∈ F
  · change Hit (reserved F (slot e) id x.val) (readBits e F c g) at hx
    have hi := hx (slot e (i,j) (x.val i) (x.val j)) (mem_image.mpr ⟨(i,j),hp,rfl⟩)
    exact ho i j hij _ _ (hu.ne hij.ne) hr
      ((read_slot h.buckets h.ordered c g (i,j) hp (x.val i) (x.val j)).mp hi)
  obtain ⟨_,hn⟩ := x.property i j hij hp
  have hno : ¬ R i j (u i) (u j) := decide_eq_false_iff_not.mp hn
  exact hno hr

end Placement

end Ramsey.ReserveJanson
