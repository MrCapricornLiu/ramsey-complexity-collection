module
public import Ramsey.CellDag.Averages
public import Ramsey.CellCommon.Columns
public import Ramsey.CellCommon.Numbers

/-! # Common neighbours of a fixed root set -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellCommon
open BinaryRamsey CellDag


theorem count_tail {Y X : Type} [Fintype Y] [Fintype X] [DecidableEq Y] [DecidableEq X]
    (c : Bool) {a b n : ℝ} {r : ℕ}
    (hcard : (Fintype.card Y : ℝ) * Fintype.card X ≤ n) (hn : 0 < n)
    (hb : 0 ≤ b) (hE : (Fintype.card Y : ℝ) / 2 ^ Fintype.card X + b ≤ a)
    (hr : 4 * n * r ≤ b^2) :
    (𝔼 v : Y × X → Bool, flag (a < count c v)) ≤ (1/2:ℝ)^r := by
  refine CellDag.bit_tail (I:=Y × X) (S:=univ) (f:=count c) (r:=r) (n:=n) (a:=a) (δ:=b)
    (P:=fun v => a < count c v) (count_uses c) (count_changes c) ?_ hn hb
    (fun _ h => le_of_lt h) ?_ hr
  · simpa only [card_univ,Fintype.card_prod,Nat.cast_mul] using hcard
  · rwa [count_mean]

variable {m : ℕ}

/-- Each candidate outside T reads a word with one coordinate per root.
The ordered pairs never contain a loop or an opposite pair. -/
def endpoints (T : Finset (Vert m)) (i : (↥(Tᶜ)) × T) : Vert m × Vert m :=
  (i.2.val,i.1.val)

theorem endpoints_injective (T : Finset (Vert m)) : Injective (endpoints T) := by
  intro i j h
  exact Prod.ext (Subtype.ext (congrArg Prod.snd h)) (Subtype.ext (congrArg Prod.fst h))

theorem endpoints_ne (T : Finset (Vert m)) (i j : (↥(Tᶜ)) × T) :
    (endpoints T i).1 ≠ (endpoints T j).2 := by
  intro h
  change i.2.val = j.1.val at h
  exact (mem_compl.mp j.1.property) (h ▸ i.2.property)

theorem endpoints_swap (T : Finset (Vert m)) (i j : (↥(Tᶜ)) × T)
    (h : endpoints T j = (endpoints T i).swap) : (endpoints T i).1 = (endpoints T i).2 :=
  (endpoints_ne T j i (congrArg Prod.fst h)).elim

theorem mem_common {g : RG m} {c : Bool} {T : Finset (Vert m)} {v : Vert m} :
    v ∈ common g c T ↔ ∀ u ∈ T, u ≠ v ∧ edge g u v = c := by
  simp [common,neighbours]

theorem read_common (g : RG m) (c : Bool) (T : Finset (Vert m)) :
    common g c T =
      (constantRows c (readEdge g ∘ endpoints T)).image (fun v => v.val) := by
  ext v
  rw [mem_common,mem_image]
  constructor
  · intro h
    have hn : v ∈ Tᶜ := mem_compl.mpr (fun hv => (h v hv).1 rfl)
    refine ⟨⟨v,hn⟩,mem_constantRows.mpr ?_,rfl⟩
    intro u
    rw [comp_apply,readEdge,ite_eq_right (endpoints_ne T (⟨v,hn⟩,u) (⟨v,hn⟩,u))]
    exact (h _ u.property).2
  · rintro ⟨w,hw,rfl⟩ u hu
    let p := (w,(⟨u,hu⟩ : T))
    have he := mem_constantRows.mp hw p.2
    rw [comp_apply,readEdge,ite_eq_right (endpoints_ne T p p)] at he
    exact ⟨endpoints_ne T p p,he⟩

theorem count_common (g : RG m) (c : Bool) (T : Finset (Vert m)) :
    count c (readEdge g ∘ endpoints T) = ((common g c T).card : ℝ) := by
  rw [count,read_common,card_image_of_injective _ Subtype.val_injective]

/-- The common-neighbour count uses just the independent edges between
the root set and its complement. -/
theorem fixed_set (hm : 64 ≤ m) (c : Bool) (T : Finset (Vert m)) (hT : T.card = roots m) :
    (𝔼 g : RG m, flag (2^(largeWidth m) < (common g c T).card)) ≤
      (1/2:ℝ)^(m*roots m + m) := by
  have hY : Fintype.card (↥(Tᶜ)) ≤ 2^m := by
    rw [Fintype.card_coe,← card_vert]
    exact card_le_univ _
  have hX : Fintype.card (↥T) = roots m := (Fintype.card_coe _).trans hT
  let f := fun v : (↥(Tᶜ)) × T → Bool => flag ((2:ℝ)^(largeWidth m) < count c v)
  have hmean := word_uniform (endpoints_injective T) (endpoints_swap T) f
  have he (g : RG m) : f (readEdge g ∘ endpoints T) =
      flag (2^(largeWidth m) < (common g c T).card) := by
    unfold f
    rw [count_common]
    congr 1
    exact propext (by norm_cast)
  simp_rw [he] at hmean
  rw [hmean]
  apply count_tail c _ _ _ _ (scale_real hm)
  · rw [hX]
    have hr : roots m ≤ m := Nat.sqrt_le_self _
    exact_mod_cast Nat.mul_le_mul hY hr
  · have : 0 < m := by omega
    positivity
  · positivity
  · rw [hX]
    exact mean_slack hY

end Ramsey.CellCommon
