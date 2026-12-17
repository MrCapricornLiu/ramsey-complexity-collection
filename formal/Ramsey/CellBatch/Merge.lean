module
public import Ramsey.CellBatch.Blocks

/-! # Storing a nonempty block in a derivation prefix -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBatch
open CellDag BinaryRamsey Local Local.Search
open Parity (K V Func)

variable {m n k : ℕ} {g : RG m} {χ : Point m → Fin 3} {j : Fin 3}

theorem retain {L : Rows g n} {R : Rows g k} {A : Set (Assignment m)}
    (h : L.Extends R) (ha : Stored L A) : Stored R A := by
  obtain ⟨D,hd,he⟩ := ha
  exact ⟨D,h D hd,he⟩

/-- A singleton is derived directly from the corresponding Ramsey input. -/
theorem singleton_row (hm : 32 ≤ m) (hχ : Interpolates χ)
    (L : Rows g n) (i : Pairs m) (z : Point m) :
    ∃ R : Rows g (n+1), L.Extends R ∧ Stored R (region g i {z}) := by
  have hz : ∀ y ∈ ({z} : Finset (Point m)), χ y = χ z := by simp
  obtain ⟨D,hd,he⟩ := exact_line hm hχ hz g i
  let t := Near.pack m (i,z)
  let p := StrictResPC.indicator K (Core.signed g t)
  have hp : p ∈ ramseyInputs (Positions m) K g := by
    rw [← Core.range_eq]
    exact ⟨t,rfl⟩
  have hit (x : Assignment m) (hx : falsifies D x) : booleanEval p x = 1 := by
    obtain ⟨hy,hb⟩ := (he x).mp hx
    have hy' := mem_singleton.mp hy
    have ht : Near.Hit g (i,z) x := ⟨hy',hy' ▸ hb⟩
    change Near.atom g (i,z) x = 1
    rw [Near.eval_atom,ite_eq_left ht]
  obtain ⟨R,hR,hD⟩ := L.push hd (.inl ⟨p,hp,hit⟩)
  exact ⟨R,hR,D,hD,fun x => (he x).mpr⟩

/-- Appending one more point to a stored block takes its input and one
binary rule. Either of the earlier rows can be reused later. -/
theorem insert_row (hm : 32 ≤ m) (hχ : Interpolates χ)
    {S : Finset (Point m)} {z : Point m} (hs : ∀ w ∈ insert z S, χ w = j)
    {L : Rows g n} {i : Pairs m} (ha : Stored L (region g i S)) :
    ∃ R : Rows g (n+1+1), L.Extends R ∧ Stored R (region g i (insert z S)) := by
  obtain ⟨T,hT,E,hE,he⟩ := singleton_row hm hχ L i z
  obtain ⟨D,hD,hd⟩ := retain hT ha
  obtain ⟨C,hC,hc⟩ := exact_line hm hχ hs g i
  have union (x : Assignment m) (hx : falsifies C x) :
      falsifies D x ∨ falsifies E x := by
    obtain ⟨hy,hb⟩ := (hc x).mp hx
    rcases mem_insert.mp hy with hz | hw
    · exact .inr (he x ⟨mem_singleton.mpr hz,hb⟩)
    · exact .inl (hd x ⟨hw,hb⟩)
  obtain ⟨R,hR,hR'⟩ := T.push hC (.inr ⟨D,E,hD,hE,union⟩)
  exact ⟨R,hT.trans hR,C,hR',fun x => (hc x).mpr⟩

/-- A nonempty group of size s uses 2s - 1 new rows. -/
theorem block_rows (hm : 32 ≤ m) (hχ : Interpolates χ)
    (L : Rows g n) (i : Pairs m) {S : Finset (Point m)}
    (hs : ∀ w ∈ S, χ w = j) (hn : S.Nonempty) :
    ∃ (k : ℕ) (R : Rows g k), L.Extends R ∧ Stored R (region g i S) ∧
      k + 1 = n + 2*S.card := by
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert z S hz ih =>
    by_cases hn' : S.Nonempty
    · obtain ⟨k,T,hT,ht,hk⟩ := ih (fun w hw => hs w (mem_insert_of_mem hw)) hn'
      obtain ⟨R,hR,hr⟩ := insert_row hm hχ hs ht
      refine ⟨_,R,hT.trans hR,hr,?_⟩
      rw [card_insert_of_notMem hz]
      omega
    · have he := not_nonempty_iff_eq_empty.mp hn'
      subst S
      obtain ⟨R,hR,hr⟩ := singleton_row hm hχ L i z
      exact ⟨_,R,hR,hr,by simp⟩

end Ramsey.CellBatch
