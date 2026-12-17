module
public import Ramsey.Signed.Independence

/-! # The random multipartite formulation with assignments only on missing pairs -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n : ℕ}

theorem range_iff (r n : ℕ) (hn : 0 < n) :
    (r:ℝ) ≤ Real.logb 2 n / 4096 ↔ 2^(4096*r) ≤ n := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4096),
    Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  have he : (r:ℝ) * 4096 = ((4096*r:ℕ):ℝ) := by push_cast; ring
  rw [he,Real.rpow_natCast]
  exact_mod_cast Iff.rfl

def partOf (v : Vertex r n) : Fin (r+r) := (ofLex v).1

/-- The graph with no same-part edges. Unused bits have no effect on it. -/
def multipartite (ω : Bits r n) : SimpleGraph (Vertex r n) where
  Adj u v := partOf u ≠ partOf v ∧ (graph ω).Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem part_cross (i j : Fin r) (x y : Fin n) :
    partOf (left i x) ≠ partOf (right j y) := by
  intro h
  have he : i.val = r+j.val := congrArg Fin.val h
  omega

theorem part_left {i j : Fin r} (h : i ≠ j) (x y : Fin n) :
    partOf (left i x) ≠ partOf (left j y) := (Fin.castAdd_injective r r).ne h

theorem part_right {i j : Fin r} (h : i ≠ j) (x y : Fin n) :
    partOf (right i x) ≠ partOf (right j y) := (Fin.natAdd_injective r r).ne h

theorem multipartite_cross (ω : Bits r n) (i j : Fin r) (x y : Fin n) :
    (multipartite ω).Adj (left i x) (right j y) ↔
      (graph ω).Adj (left i x) (right j y) := and_iff_right (part_cross i j x y)

theorem multipartite_tests (ω : Bits r n) (d : ℕ) (T : Tables r n d) :
    Tests (multipartite ω) d T ↔ Tests (graph ω) d T := by
  simp only [Tests,multipartite_cross]
  apply and_congr_right
  intro _
  constructor
  · intro h X Y hx hy
    exact h X Y (fun i j hn => ⟨part_left hn _ _,hx i j hn⟩)
      (fun i j hn => ⟨part_right hn _ _,hy i j hn⟩)
  · intro h X Y hx hy
    exact h X Y (fun i j hn => (hx i j hn).2) (fun i j hn => (hy i j hn).2)

theorem multipartite_optimal_iff (ω : Bits r n) :
    Optimal (multipartite ω) ↔ Optimal (graph ω) := by
  simp only [Optimal,multipartite_tests]

end

section
variable {r n d : ℕ}

def Relevant (z : BitKey r n) : Prop :=
  z.1 < z.2 ∧ partOf z.1 ≠ partOf z.2

abbrev Sample (r n : ℕ) := {z : BitKey r n // Relevant z} → Bool

def supply (U : Sample r n) : Bits r n :=
  fun z => if h : Relevant z then U ⟨z,h⟩ else false

/-- A single fair bit for each unordered pair lying in distinct parts. -/
def draw (U : Sample r n) := multipartite (supply U)

theorem relevant_between {v w : Vertex r n} (h : partOf v ≠ partOf w) :
    Relevant (min v w,max v w) := by
  have hn : v ≠ w := fun e => h (congrArg partOf e)
  rcases lt_or_gt_of_ne hn with hl|hl
  · rw [min_eq_left hl.le,max_eq_right hl.le]
    exact ⟨hl,h⟩
  · rw [min_eq_right hl.le,max_eq_left hl.le]
    exact ⟨hl,h.symm⟩

theorem draw_read (ω : Bits r n) :
    draw (ω ∘ Subtype.val) = multipartite ω := by
  ext v w
  change (partOf v ≠ partOf w ∧ v ≠ w ∧
    supply (ω ∘ Subtype.val) (min v w,max v w) = true) ↔
    partOf v ≠ partOf w ∧ v ≠ w ∧ ω (min v w,max v w) = true
  apply and_congr_right
  intro h
  simp [supply,relevant_between h]

theorem draw_avg (f : SimpleGraph (Vertex r n) → ℝ) :
    (𝔼 U, f (draw U)) = 𝔼 ω, f (multipartite ω) := by
  have hi : Injective (Subtype.val : {z : BitKey r n // Relevant z} → BitKey r n) :=
    Subtype.val_injective
  have he := avg_read hi (fun U => f (draw U))
  simp_rw [draw_read] at he
  exact he.symm

end

section
variable {r n d : ℕ}

/-- A vector is supplied only for an actually missing cross pair. -/
abbrev MissingAssignment (G : SimpleGraph (Vertex r n)) (d : ℕ) :=
  ∀ (i j : Fin r) (x y : Fin n), ¬G.Adj (left i x) (right j y) → Dual d

def zeroExtend (G : SimpleGraph (Vertex r n)) (v : MissingAssignment G d) : Tables r n d :=
  fun i j x y => if h : G.Adj (left i x) (right j y) then 0 else v i j x y h

def Detects (G : SimpleGraph (Vertex r n)) (v : MissingAssignment G d) : Prop :=
  ∀ X Y : Side r n,
    (∀ i i', i ≠ i' → G.Adj (left i (X i)) (left i' (X i'))) →
    (∀ j j', j ≠ j' → G.Adj (right j (Y j)) (right j' (Y j'))) →
    (∃ i j, ¬G.Adj (left i (X i)) (right j (Y j))) →
    (∑ i, ∑ j, zeroExtend G v i j (X i) (Y j)) ≠ 0

theorem detects_iff (G : SimpleGraph (Vertex r n)) (v : MissingAssignment G d) :
    Detects G v ↔ Tests G d (zeroExtend G v) := by
  constructor
  · exact fun h => ⟨fun i j x y he => by simp [zeroExtend,he],h⟩
  · exact fun h => h.2

theorem missing_exists_iff (G : SimpleGraph (Vertex r n)) (d : ℕ) :
    (∃ v : MissingAssignment G d, Detects G v) ↔ ∃ T : Tables r n d, Tests G d T := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨zeroExtend G v,(detects_iff G v).mp hv⟩
  · rintro ⟨T,ht⟩
    let v : MissingAssignment G d := fun i j x y _ => T i j x y
    have he : zeroExtend G v = T := by
      ext i j x y
      by_cases h : G.Adj (left i x) (right j y)
      · simp [zeroExtend,h,ht.1 _ _ _ _ h]
      simp [zeroExtend,h,v]
    refine ⟨v,(detects_iff G v).mpr ?_⟩
    rwa [he]

def Minimum (G : SimpleGraph (Vertex r n)) : Prop :=
  IsLeast {d : ℕ | ∃ v : MissingAssignment G d, Detects G v} (r*r)

theorem minimum_iff (G : SimpleGraph (Vertex r n)) :
    Minimum G ↔ Optimal G := by simp only [Minimum,Optimal,missing_exists_iff]

end

section
def Question3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
    (r:ℝ) ≤ Real.logb 2 n / 4096 →
      (𝔼 U : Sample r n, mark (¬ ∀ d (v : MissingAssignment (draw U) d), Detects (draw U) v →
        (r:ℝ)^2 * Real.logb 2 (4/3) ≤ d + ε)) < ε

theorem question3 : Question3 := by
  intro ε he
  filter_upwards [sharp ε he,eventually_gt_atTop 0] with n hn hn'
  intro r hr hsize
  let f (G : SimpleGraph (Vertex r n)) := mark (¬ ∀ d (v : MissingAssignment G d),
    Detects G v → (r:ℝ)^2 * Real.logb 2 (4/3) ≤ d + ε)
  change (𝔼 U : Sample r n, f (draw U)) < ε
  rw [draw_avg]
  apply lt_of_le_of_lt _ (hn r hr ((range_iff _ _ hn').mp hsize))
  apply expect_le_expect
  intro ω _
  apply mark_mono
  intro hb hs
  apply hb
  intro d v hv
  exact hs d _ ((multipartite_tests _ _ _).mp ((detects_iff _ _).mp hv))

end

section
/-- Uniform exact optimum in the direct probability space of the question. -/
theorem minimum_exact :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r:ℝ) ≤ Real.logb 2 n / 4096 →
        (𝔼 U : Sample r n, mark (¬ Minimum (draw U))) < ε := by
  intro ε he
  filter_upwards [optimal ε he,eventually_gt_atTop 0] with n hn hn'
  intro r hr hsize
  rw [draw_avg (fun G => mark (¬ Minimum G))]
  simp only [minimum_iff,multipartite_optimal_iff]
  exact hn r hr ((range_iff r n hn').mp hsize)

end


end Ramsey.Signed
