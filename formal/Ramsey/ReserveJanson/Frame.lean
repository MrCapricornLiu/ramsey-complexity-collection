module
public import Ramsey.ReserveJanson.CoverGoal

/-! # Encoding masks and label codes without storing any sampling weights -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} {k q L : ℕ}

/-- A bucket table, a reservation, a colour, the masks, and one optional
subdomain number per local label. The masks use at most k cubed bits. -/
abbrev Frame (V : Type) (k q : ℕ) :=
  (Fin k → Fin q → V) × Finset (Index k) × Bool ×
    (Fin k → Finset (Index k)) × (Fin k → Fin q → Option (Fin q))

namespace Frame

def bucket (h : Frame V k q) := h.1
def pairs (h : Frame V k q) := h.2.1
def colour (h : Frame V k q) := h.2.2.1
def mask (h : Frame V k q) := h.2.2.2.1
def tags (h : Frame V k q) := h.2.2.2.2

/-- Enumerate strings on the declared mask only. Entries outside it need
not be reconstructed by the reader. -/
def store (S : Finset (Index k)) (t : Token k L) (hs : L ^ S.card ≤ q) : Fin q :=
  Fin.castLE (by simpa [Fintype.card_fun] using hs :
    Fintype.card (↥S → Fin L) ≤ q) ((Fintype.equivFin _) (S.restrict t))

def symbol (L : ℕ) (S : Finset (Index k)) (a : Option (Fin q))
    (j : Index k) : Option (Fin L) :=
  a.bind fun b =>
    if hb : b.val < Fintype.card (↥S → Fin L) then
      if hj : j ∈ S then
        some ((Fintype.equivFin (↥S → Fin L)).symm ⟨b.val,hb⟩ ⟨j,hj⟩)
      else none
    else none

theorem symbol_store (S : Finset (Index k)) (t : Token k L) (hs : L ^ S.card ≤ q)
    {j : Index k} (hj : j ∈ S) :
    symbol L S (some (store S t hs)) j = some (t j) := by
  simp only [symbol, store, Option.bind_some, Fin.val_castLE, dite_eq_left (Fin.isLt _),
    dite_eq_left hj, Fin.eta, Equiv.symm_apply_apply]
  rfl

def pack (e : Fin k → Fin q → V) (F : Finset (Index k)) (c : Bool)
    (K : Fin k → Finset (Index k)) (active : Fin k → Fin q → Prop)
    (code : Fin k → Fin q → Token k L) (fits : ∀ i, L ^ (K i).card ≤ q) : Frame V k q :=
  (e, F, c, K, fun i a => if active i a then some (store (K i) (code i a) (fits i)) else none)

def entry (L : ℕ) (h : Frame V k q) (i : Fin k) (a : Fin q) (j : Index k) :=
  symbol L (mask h i) (tags h i a) j

theorem entry_pack (e : Fin k → Fin q → V) (F : Finset (Index k)) (c : Bool)
    (K : Fin k → Finset (Index k)) (active : Fin k → Fin q → Prop)
    (code : Fin k → Fin q → Token k L) (fits : ∀ i, L ^ (K i).card ≤ q)
    (i : Fin k) (a : Fin q) {j : Index k} (hj : j ∈ K i) :
    entry L (pack e F c K active code fits) i a j =
      if active i a then some (code i a j) else none := by
  by_cases h : active i a
  · simpa only [entry, mask, tags, pack, ite_eq_left h] using
      symbol_store (K i) (code i a) (fits i) hj
  simp [entry, mask, tags, pack, h, symbol]

/-- A deterministic reader selects one common entry with small left fibres.
If none is available, the pair costs no space in this record. -/
def usable (L : ℕ) (h : Frame V k q) (p j : Index k) : Prop :=
  p.1 < p.2 ∧ p ∉ pairs h ∧ j ∈ mask h p.1 ∧ j ∈ mask h p.2 ∧
    ∀ c : Fin L, L * (univ.filter fun a => entry L h p.1 a j = some c).card ≤ q

def select (L : ℕ) (h : Frame V k q) (p : Index k) : Option (Index k) :=
  if hs : ∃ j, usable L h p j then some (Classical.choose hs) else none

def left (L : ℕ) (h : Frame V k q) (p : Index k) (a : Fin q) :=
  (select L h p).bind (entry L h p.1 a)

def right (L : ℕ) (h : Frame V k q) (p : Index k) (b : Fin q) :=
  (select L h p).bind (entry L h p.2 b)

def detail (V : Type) (k q L : ℕ) : Matrix (Frame V k q) (Fin k) (Fin q) :=
  fun h p a b => ∃ t, left L h p a = some t ∧ right L h p b = some t

theorem compatible (V : Type) (k q : ℕ) (hL : 0 < L) :
    Compatible q L (detail V k q L) (left L) (right L) := by
  refine ⟨hL, (Fintype.card_fin q).le, ?_, fun _ _ _ _ h => h⟩
  intro h p c
  by_cases hs : ∃ j, usable L h p j
  · simpa only [left, select, dite_eq_left hs, Option.bind_some] using
      (Classical.choose_spec hs).2.2.2.2 c
  simp [left, select, hs]

end Frame

end Ramsey.ReserveJanson
