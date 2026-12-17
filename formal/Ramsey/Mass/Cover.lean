module
public import Ramsey.Mass.Link

@[expose] public section

/-! # Quadratic lower bounds from avoidance

Covering the assignments of even one prescribed selector costs more than
m² N² / 2³² single-input consequences. This gives bounds for equation
resolution over every field and for shared products over the binary field.
-/

noncomputable section
open scoped Classical
open BinaryRamsey
namespace Ramsey.Mass

open Parity (leaf)

variable {m n d : ℕ} {g : RG m} {c : Bool}

theorem Avoids.minimum_fixed {R : Type} [Fintype R] (h : Avoids g c ((m:ℝ)^2/2^31))
    (L : R → Set (Assignment m)) (hs : ∀ r, leaf (Positions m) g (L r))
    (hc : ∀ a, a none = c → ∃ r, a ∈ L r) :
    m^2 * (2^m)^2 < 2^32 * Fintype.card R := by
  by_contra! hn
  obtain ⟨a,ha,hm⟩ := h.misses L hs hn
  obtain ⟨r,hr⟩ := hc a ha
  exact hm r hr

theorem Avoids.minimum {R : Type} [Fintype R] (h : Avoids g c ((m:ℝ)^2/2^31))
    (L : R → Set (Assignment m)) (hs : ∀ r, leaf (Positions m) g (L r))
    (hc : ∀ a, ∃ r, a ∈ L r) :
    m^2 * (2^m)^2 < 2^32 * Fintype.card R :=
  h.minimum_fixed L hs (fun a _ => hc a)

/-- A small subfamily of original clauses admits the prescribed selector. -/
theorem Avoids.small_satisfiable (h : Avoids g c ((m:ℝ)^2/2^31)) (U : Finset (Clause m))
    (hU : ∀ C ∈ U, IsInput (simple g) C) (hn : 2^32 * U.card ≤ m^2 * (2^m)^2) :
    ∃ a : Assignment m, a none = c ∧ ∀ C ∈ U, Sat a C := by
  let L := fun C : U => {a | ¬ Sat a C.val}
  have hs (C) : leaf (Positions m) g (L C) := by
    obtain ⟨i,j,hij,x,y,he⟩ := hU C.val C.property
    refine ⟨i,j,hij.ne,x,y,fun a ha => ?_⟩
    change ¬ Sat a C.val at ha
    rw [he] at ha
    rw [booleanEval_ramseyInput,ite_eq_left ((sat_clause g a i j x y).mp ha)]
  obtain ⟨a,ha,hm⟩ := h.misses L hs (by simpa using hn)
  exact ⟨a,ha,fun C hC => not_not.mp (hm ⟨C,hC⟩)⟩

theorem Avoids.resolution (h : Avoids g c ((m:ℝ)^2/2^31)) {F : Type} [Field F]
    (π : ResPC (ramseyInputs (Positions m) F g) d n) :
    m^2 * (2^m)^2 < 2^31 * (n+1) := by
  obtain ⟨U,hu,hc,hl⟩ := π.small_cover
  let L := fun p : U => {a | booleanEval p.val a = 1}
  have hs (p) : leaf (Positions m) g (L p) := by
    obtain ⟨i,j,hij,x,y,he⟩ := hu p.property
    refine ⟨i,j,hij,x,y,fun a ha => ?_⟩
    change booleanEval p.val a = 1 at ha
    rw [he,booleanEval_ramseyInput] at ha
    rw [booleanEval_ramseyInput]
    split at ha
    · rename_i ht
      exact ite_eq_left ht
    · exact (zero_ne_one ha).elim
  have hc' (x) : ∃ r, x ∈ L r := by
    obtain ⟨p,hp,he⟩ := hc x
    exact ⟨⟨p,hp⟩,he⟩
  have hb := h.minimum L hs hc'
  rw [Fintype.card_coe, show (2:ℕ)^32 = 2^31 * 2 from pow_succ _ _, mul_assoc] at hb
  exact hb.trans_le (Nat.mul_le_mul_left _ hl)

theorem Avoids.products (h : Avoids g c ((m:ℝ)^2/2^31))
    (π : Parity.ProductProof (leaf (Positions m) g) d n) :
    m^2 * (2^m)^2 < 2^32 * π.used.card := by
  obtain ⟨T,ht,hs,hc⟩ := π.small_basis
  let L := fun f : T => {a | f.val a ≠ 0}
  have hc' (a) : ∃ f, a ∈ L f := by
    obtain ⟨f,hf,he⟩ := hc a
    exact ⟨⟨f,hf⟩,he⟩
  have hb := h.minimum L (fun f => hs f.val f.property) hc'
  rw [Fintype.card_coe] at hb
  exact hb.trans_le (Nat.mul_le_mul_left _ ht)

end Ramsey.Mass
