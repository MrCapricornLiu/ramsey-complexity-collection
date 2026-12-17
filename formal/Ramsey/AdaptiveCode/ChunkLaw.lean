module
public import Ramsey.AdaptiveCode.ChunkGoal

/-! # Joint law of cross-row observations

Index a raw bit by its trial and its ordered pair of labels in distinct
rows. Packing makes the map from these indices to the global matrix
injective. Restricting the global matrix and restricting the independent
trial matrices therefore give the same uniform array of raw bits.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {ι J T V : Type}

private abbrev Arc (ι J : Type) :=
  {p : (ι × J) × (ι × J) // p.1.1 ≠ p.2.1}

private def globalEntry (d : T → ι → J → V) (z : T × Arc ι J) : V × V :=
  (uncurry (d z.1) z.2.val.1, uncurry (d z.1) z.2.val.2)

private theorem globalEntry_injective {d : T → ι → J → V} (hd : ChunkPacking d) :
    Injective (globalEntry d) := by
  rintro ⟨t, ⟨⟨⟨i,x⟩,⟨j,y⟩⟩,hij⟩⟩ ⟨u, ⟨⟨⟨i',x'⟩,⟨j',y'⟩⟩,_⟩⟩ he
  change (d t i x, d t j y) = (d u i' x', d u j' y') at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hi := hd.sameRow h₁
  have hj := hd.sameRow h₂
  subst i' j'
  have htu := hd.unique hij h₁ h₂
  subst u
  have hx : (i,x) = (i,x') := hd.injective t (a₁ := (i,x)) (a₂ := (i,x')) h₁
  have hy : (j,y) = (j,y') := hd.injective t (a₁ := (j,y)) (a₂ := (j,y')) h₂
  exact Prod.ext rfl (Subtype.ext (Prod.ext hx hy))

private def localEntry (z : T × Arc ι J) : T × (ι × J) × (ι × J) := (z.1, z.2.val)

private theorem localEntry_injective :
    Injective (localEntry (T := T) (ι := ι) (J := J)) := by
  intro a b h
  have ht := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  exact Prod.ext ht (Subtype.ext he)

private def readEntries (w : T × Arc ι J → Bool) : T → ChunkRel ι J :=
  fun t x y => if h : x.1 ≠ y.1 then
    xor (w (t, ⟨(x,y),h⟩)) (w (t, ⟨(y,x),h.symm⟩)) = true else False

private def flatten : (T → BitsGraph V) ≃ (T × V × V → Bool) where
  toFun a z := a z.1 z.2.1 z.2.2
  invFun b t x y := b (t,x,y)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem read_global (d : T → ι → J → V) (g : BitsGraph V) :
    (fun t => cross (fun v u => edge g v u = true) (d t)) =
      readEntries ((Equiv.curry V V Bool).symm g ∘ globalEntry d) := by
  funext t x y
  apply propext
  unfold cross readEntries
  by_cases h : x.1 ≠ y.1
  · rw [dite_eq_left h]
    exact ⟨fun p => p.2, fun p => ⟨h, p⟩⟩
  · rw [dite_eq_right h]
    exact ⟨fun p => h p.1, False.elim⟩

private theorem read_local (a : T → BitsGraph (ι × J)) :
    (fun t => chunkEdges (a t)) = readEntries (flatten a ∘ localEntry) := by
  funext t x y
  apply propext
  unfold chunkEdges readEntries
  by_cases h : x.1 ≠ y.1
  · rw [dite_eq_left h]
    exact ⟨fun p => p.2, fun p => ⟨h, p⟩⟩
  · rw [dite_eq_right h]
    exact ⟨fun p => h p.1, False.elim⟩

private theorem restrict_bits {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A → B) (he : Injective e) (f : (A → Bool) → ℝ) :
    (𝔼 z : B → Bool, f (z ∘ e)) = 𝔼 w, f w := by
  let S := Set.range e
  let relabel : (S → Bool) ≃ (A → Bool) :=
    Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl Bool)
  let split : (B → Bool) ≃ (A → Bool) × (↥(Sᶜ) → Bool) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)).trans
      (Equiv.prodCongr relabel (Equiv.refl _))
  trans 𝔼 p : (A → Bool) × (↥(Sᶜ) → Bool), f p.1
  · exact Fintype.expect_equiv split _ _ fun _ => rfl
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

section Joint

variable [Fintype ι] [Fintype J] [Fintype T] [Fintype V]
  [DecidableEq ι] [DecidableEq J] [DecidableEq T] {d : T → ι → J → V}

/-- Any observable of the entire array of cross-row graphs sees independent
trials, even when several trials share vertices in one row. -/
theorem chunk_law_bool [DecidableEq V] (hd : ChunkPacking d)
    (f : (T → ChunkRel ι J) → ℝ) :
    (𝔼 g : BitsGraph V, f (fun t => cross (fun v u => edge g v u = true) (d t))) =
      𝔼 a : T → BitsGraph (ι × J), f (fun t => chunkEdges (a t)) := by
  let F := fun w : T × Arc ι J → Bool => f (readEntries w)
  calc
    _ = 𝔼 z : V × V → Bool, F (z ∘ globalEntry d) :=
      Fintype.expect_equiv (Equiv.curry V V Bool).symm _ _ fun g => congrArg f (read_global d g)
    _ = 𝔼 w, F w := restrict_bits _ (globalEntry_injective hd) F
    _ = 𝔼 z : T × (ι × J) × (ι × J) → Bool, F (z ∘ localEntry) :=
      (restrict_bits _ localEntry_injective F).symm
    _ = _ := (Fintype.expect_equiv flatten _ _ fun a => congrArg f (read_local a)).symm

end Joint

section Upper

variable [LinearOrder V]

/-- XOR each strict upper entry with its opposite, keeping all remaining
entries. This triangular change of variables is its own inverse. -/
private def toggle (g : BitsGraph V) : BitsGraph V :=
  fun v u => if v < u then edge g v u else g v u

private theorem toggle_involutive : Involutive (toggle (V := V)) := by
  intro g
  funext v u
  by_cases h : v < u
  · simp [toggle, edge, h, not_lt.mpr h.le]
  · simp [toggle, h]

private def upper : BitsGraph V ≃ (V × V → Bool) :=
  (Involutive.toPerm toggle toggle_involutive).trans (Equiv.curry V V Bool).symm

private theorem upper_rand (g : BitsGraph V) :
    Unary.rand (· = true) (upper g) = (fun v u => edge g v u = true) := by
  funext v u
  apply propext
  change (v ≠ u ∧ toggle g (min v u) (max v u) = true) ↔ _
  rcases lt_trichotomy v u with h | rfl | h
  · simp [toggle, h, h.ne, min_eq_left h.le, max_eq_right h.le]
  · simp [edge]
  · simp [toggle, h, h.ne', min_eq_right h.le, max_eq_left h.le, edge, Bool.xor_comm]

/-- Change variables between the two graph models for every graph observable. -/
theorem rand_edge_law [Fintype V] (f : (V → V → Prop) → ℝ) :
    (𝔼 g : V × V → Bool, f (Unary.rand (· = true) g)) =
      𝔼 g : BitsGraph V, f (fun v u => edge g v u = true) := by
  symm
  exact Fintype.expect_equiv upper _ _ fun g => congrArg f (upper_rand g).symm

/-- The same joint law for graphs sampled from their strict upper triangle. -/
theorem chunk_law [Fintype ι] [Fintype J] [Fintype T] [Fintype V]
    [DecidableEq ι] [DecidableEq J] [DecidableEq T]
    {d : T → ι → J → V} (hd : ChunkPacking d) (f : (T → ChunkRel ι J) → ℝ) :
    (𝔼 g : V × V → Bool, f (fun t => cross (Unary.rand (· = true) g) (d t))) =
      𝔼 a : T → BitsGraph (ι × J), f (fun t => chunkEdges (a t)) :=
  (rand_edge_law (fun R => f (fun t => cross R (d t)))).trans (chunk_law_bool hd f)

end Upper

end Ramsey.AdaptiveCode
