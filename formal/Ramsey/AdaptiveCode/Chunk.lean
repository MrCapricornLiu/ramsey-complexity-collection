module
public import Ramsey.AdaptiveCode.ChunkLaw

/-! # Single-trial detection and the affine family of trials -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {ι J V X F : Type}

/-- On a fixed tuple the cross-row guard is already supplied by the family. -/
theorem chunkFamily_cross (R : V → V → Prop) (d : ι → J → V) (e : X ↪ J)
    (S : Finset ι) (x : ι → X) :
    (chunkFamily (cross R d) e).K S x ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R (d i (e (x i))) (d j (e (x j))) :=
  ⟨fun h i hi j hj hij => (h i hi j hj hij).2,
   fun h i hi j hj hij => ⟨hij, h i hi j hj hij⟩⟩

private theorem family_ext {G H : Family ι X} (h : ∀ S x, G.K S x ↔ H.K S x) : G = H := by
  cases G
  cases H
  congr 1
  exact funext fun S => funext fun x => propext (h S x)

theorem chunkFamily_edge (d : ι → J → V) (e : X ↪ J) (g : BitsGraph V) :
    chunkFamily (cross (fun v u => edge g v u = true) d) e =
      sampled (alwaysOn ι) (restrictRows (fun i x => d i (e x)) g) := by
  apply family_ext
  intro S x
  rw [chunkFamily_cross]
  constructor
  · intro h
    exact ⟨fun _ _ => trivial, fun i hi j hj hij => Bool.xor_iff_ne.mp (h i hi j hj hij)⟩
  · exact fun h i hi j hj hij => Bool.xor_iff_ne.mpr (h.2 i hi j hj hij)

section Single

variable [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]

/-- Reindexing a trial by any common embedding gives the row sample law
for every observable of the induced clique family. -/
theorem chunk_expect_bool [Fintype V] [DecidableEq V] (d : ι → J → V)
    (hd : Injective (uncurry d)) (e : X ↪ J) (f : Family ι X → ℝ) :
    (𝔼 g : BitsGraph V, f (chunkFamily (cross (fun v u => edge g v u = true) d) e)) =
      𝔼 a : Sample ι X Unit, f (sampled (alwaysOn ι) a) := by
  have hj : Injective (uncurry (fun i x => d i (e x))) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have h' : (i,e x) = (j,e y) := hd (a₁ := (i,e x)) (a₂ := (j,e y)) h
    exact Prod.ext (Prod.mk.inj h').1 (e.injective (Prod.mk.inj h').2)
  simp_rw [chunkFamily_edge]
  exact expect_restrictRows _ hj (fun a => f (sampled (alwaysOn ι) a))

theorem chunk_expect_rand [Fintype V] [LinearOrder V] (d : ι → J → V)
    (hd : Injective (uncurry d)) (e : X ↪ J) (f : Family ι X → ℝ) :
    (𝔼 g : V × V → Bool, f (chunkFamily (cross (Unary.rand (· = true) g) d) e)) =
      𝔼 a : Sample ι X Unit, f (sampled (alwaysOn ι) a) :=
  (rand_edge_law (fun R => f (chunkFamily (cross R d) e))).trans (chunk_expect_bool d hd e f)

theorem chunk_expect [Fintype J] [DecidableEq J] (e : X ↪ J) (f : Family ι X → ℝ) :
    (𝔼 ω : BitsGraph (ι × J), f (chunkFamily (chunkEdges ω) e)) =
      𝔼 a : Sample ι X Unit, f (sampled (alwaysOn ι) a) :=
  chunk_expect_bool (fun i x => (i,x)) (fun _ _ h => h) e f

variable [Field F] {U : Submodule F (X → F)} {D : ℕ} {L N : ℝ}

/-- The probability estimate for a single independent trial. -/
theorem chunk_detect [Fintype J] [DecidableEq J] (ctrl : Controls ι U D L N)
    (e : X ↪ J) (q : ℕ) :
    (𝔼 ω : BitsGraph (ι × J), flag (¬ ∀ S : Finset ι, S.card ≤ q →
      Regular U (chunkFamily (chunkEdges ω) e) S)) ≤ totalErr (Fintype.card ι) q D L N :=
  (chunk_expect e (fun G => flag (¬ ∀ S : Finset ι, S.card ≤ q → Regular U G S))).le.trans
    (detect_all ctrl q)

/-- The corresponding bound on a labeled trial in the original graph. -/
theorem chunk_detect_rand [Fintype V] [LinearOrder V] (d : ι → J → V)
    (hd : Injective (uncurry d)) (ctrl : Controls ι U D L N) (e : X ↪ J) (q : ℕ) :
    (𝔼 g : V × V → Bool, flag (¬ ∀ S : Finset ι, S.card ≤ q →
      Regular U (chunkFamily (cross (Unary.rand (· = true) g) d) e) S)) ≤
      totalErr (Fintype.card ι) q D L N :=
  (chunk_expect_rand d hd e (fun G => flag (¬ ∀ S : Finset ι, S.card ≤ q → Regular U G S))).le.trans
    (detect_all ctrl q)

end Single

section Affine

variable {k B : ℕ}

private theorem same_slope {i j a b c d : ℕ} (hij : i < j)
    (hi : a + i * b = c + i * d) (hj : a + j * b = c + j * d) : b = d := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hij)
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

/-- Two equal values on distinct rows determine both line parameters. -/
theorem affineIndex_unique {r s : Fin B × Fin B} {i j : Fin k} (hij : i ≠ j)
    (hi : affineIndex r i = affineIndex s i) (hj : affineIndex r j = affineIndex s j) :
    r = s := by
  have hi' : r.1.val + i.val * r.2.val = s.1.val + i.val * s.2.val := congrArg Fin.val hi
  have hj' : r.1.val + j.val * r.2.val = s.1.val + j.val * s.2.val := congrArg Fin.val hj
  have hs : r.2.val = s.2.val := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact same_slope h hi' hj'
    · exact same_slope h hj' hi'
  rw [hs] at hi'
  exact Prod.ext (Fin.ext (Nat.add_right_cancel hi')) (Fin.ext hs)

/-- A globally injective table of chunks supplies B² trials. -/
theorem affineChunks_packing (a : (Fin k × Fin (k*B) × J) ↪ V) :
    ChunkPacking (affineChunks a) where
  injective := by
    rintro r ⟨i,x⟩ ⟨j,y⟩ h
    have he : (i, affineIndex r i, x) = (j, affineIndex r j, y) := a.injective h
    exact Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).2
  sameRow := fun h => congrArg Prod.fst (a.injective h)
  unique := fun hij h₁ h₂ => affineIndex_unique hij
    (congrArg (fun z => z.2.1) (a.injective h₁))
    (congrArg (fun z => z.2.1) (a.injective h₂))

end Affine

end Ramsey.AdaptiveCode
