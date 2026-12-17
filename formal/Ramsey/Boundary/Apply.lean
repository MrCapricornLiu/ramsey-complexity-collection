module
public import Ramsey.Boundary.Cap
public import Ramsey.Bridge

@[expose] public section

/-! # Respectful boundary expansion of the original binary Ramsey clauses

The two families of groups may overlap. Every input belongs to a constraint
group or to the background formula `Q`. The domain of a partial assignment
is the selected variable group. We represent its values by a total assignment
and require satisfaction under every extension of the values on the domain.
-/

noncomputable section
open scoped Classical
open Finset BinaryRamsey

namespace Ramsey.Boundary

variable {m Δ s : ℕ} {G : SimpleGraph (Vertex m)}

/-- The variables in the literal equations of the original clause. -/
def vars (C : Clause m) : Finset (Variable m) := C.biUnion Prod.fst

def positions (V : Finset (Variable m)) : Finset (Position m) :=
  univ.filter fun i => ∃ b : Fin m, some (i, b) ∈ V

theorem mem_positions {V : Finset (Variable m)} {i : Position m} :
    i ∈ positions V ↔ ∃ b : Fin m, some (i, b) ∈ V := by
  simp [positions]

private theorem mem_mismatch (z : Variable m) (i : Position m) (x : Vertex m) :
    z ∈ (mismatch i x).biUnion Prod.fst ↔ ∃ b : Fin m, z = some (i, b) := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨e, he, hz⟩
    obtain ⟨b, _, rfl⟩ := mem_image.mp he
    exact ⟨b, mem_singleton.mp hz⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, mem_image.mpr ⟨b, mem_univ _, rfl⟩, mem_singleton_self _⟩

theorem bit_mem_vars (G : SimpleGraph (Vertex m)) (i j k : Position m)
    (x y : Vertex m) (b : Fin m) :
    some (k, b) ∈ vars (clause G i j x y) ↔ k = i ∨ k = j := by
  by_cases h : x = y <;>
    simp only [vars, clause, h, ↓reduceIte, biUnion_insert, union_biUnion, mem_union,
      mem_mismatch] <;> simp

theorem selector_mem_vars (G : SimpleGraph (Vertex m)) (i j : Position m)
    (x y : Vertex m) :
    none ∈ vars (clause G i j x y) ↔ x ≠ y := by
  by_cases h : x = y <;>
    simp only [vars, clause, h, ↓reduceIte, biUnion_insert, union_biUnion, mem_union,
      mem_mismatch] <;> simp [h]

private theorem bit_of_position {C : Clause m} (hc : IsInput G C) {i : Position m}
    (hi : i ∈ positions (vars C)) (b : Fin m) : some (i, b) ∈ vars C := by
  obtain ⟨u, v, _, x, y, rfl⟩ := hc
  obtain ⟨b', hb'⟩ := mem_positions.mp hi
  exact (bit_mem_vars _ _ _ _ _ _ _).mpr ((bit_mem_vars _ _ _ _ _ _ _).mp hb')

private theorem positions_card {C : Clause m} (hc : IsInput G C) :
    (positions (vars C)).card ≤ 2 := by
  obtain ⟨i, j, hij, x, y, rfl⟩ := hc
  have hsub : positions (vars (clause G i j x y)) ⊆ {i, j} := by
    intro k hk
    obtain ⟨b, hb⟩ := mem_positions.mp hk
    simpa only [mem_insert, mem_singleton] using (bit_mem_vars _ _ _ _ _ _ _).mp hb
  exact (card_le_card hsub).trans (by simp [hij.ne])

def Hits (V : Finset (Variable m)) (C : Clause m) : Prop :=
  ∃ z ∈ V, z ∈ vars C

def Forces (V : Finset (Variable m)) (a : Assignment m) (C : Clause m) : Prop :=
  ∀ b : Assignment m, (∀ z ∈ V, b z = a z) → Sat b C

def Respects (Q : Finset (Clause m)) (V : Finset (Variable m)) (a : Assignment m) : Prop :=
  ∀ C ∈ Q, Hits V C → Forces V a C

private theorem input_literal {C : Clause m} (hc : IsInput G C) {e : Equation m}
    (he : e ∈ C) : ∃ z : Variable m, ∃ d : Bool, e = ({z}, d) := by
  obtain ⟨i, j, _, x, y, rfl⟩ := hc
  have hp (h : e ∈ mismatch i x ∪ mismatch j y) :
      ∃ z : Variable m, ∃ d : Bool, e = ({z}, d) := by
    rcases mem_union.mp h with h | h
    · obtain ⟨b, _, rfl⟩ := mem_image.mp h
      exact ⟨_, _, rfl⟩
    · obtain ⟨b, _, rfl⟩ := mem_image.mp h
      exact ⟨_, _, rfl⟩
  unfold clause at he
  dsimp only at he
  split at he
  · exact hp he
  · rcases mem_insert.mp he with he | he
    · exact ⟨_, _, he⟩
    · exact hp he

private theorem input_falsifiable {C : Clause m} (hc : IsInput G C) :
    ∃ b : Assignment m, ¬Sat b C := by
  obtain ⟨i, j, hij, x, y, rfl⟩ := hc
  let b : Assignment m
    | none => !(decide (G.Adj x y))
    | some (k, t) => if k = i then x t else y t
  have hi : (fun t => b (some (i, t))) = x := by funext t; simp [b]
  have hj : (fun t => b (some (j, t))) = y := by funext t; simp [b, hij.ne']
  refine ⟨b, ?_⟩
  by_cases he : x = y
  · simp [clause, he, sat_union, sat_mismatch, hi, hj]
  · have hn : b none = !(decide (G.Adj x y)) := rfl
    simp [clause, he, sat_union, sat_mismatch, hi, hj, sat_insert, holds_single, hn]

/-- For original inputs, satisfaction by all extensions is equivalent to
setting a literal true within the partial assignment's domain. -/
theorem forces_iff_literal {C : Clause m} (hc : IsInput G C)
    (V : Finset (Variable m)) (a : Assignment m) :
    Forces V a C ↔ ∃ z ∈ V, ({z}, a z) ∈ C := by
  constructor
  · intro h
    obtain ⟨c, hn⟩ := input_falsifiable hc
    let b : Assignment m := fun z => if z ∈ V then a z else c z
    obtain ⟨e, he, hbe⟩ := h b (by intro z hz; simp [b, hz])
    obtain ⟨z, d, rfl⟩ := input_literal hc he
    have hbz := (holds_single _ _ _).mp hbe
    by_cases hz : z ∈ V
    · have ha : a z = d := by simpa [b, hz] using hbz
      exact ⟨z, hz, ha.symm ▸ he⟩
    · exact (hn ⟨_, he, (holds_single _ _ _).mpr (by simpa [b, hz] using hbz)⟩).elim
  · rintro ⟨z, hz, he⟩ b hb
    exact ⟨_, he, (holds_single _ _ _).mpr (hb z hz)⟩

theorem Forces.hits {C : Clause m} {a : Assignment m} {V : Finset (Variable m)}
    (h : Forces V a C) (hc : IsInput G C) : Hits V C := by
  obtain ⟨z, hz, he⟩ := (forces_iff_literal hc V a).mp h
  exact ⟨z, hz, mem_biUnion.mpr ⟨_, he, mem_singleton_self _⟩⟩

/-- A variable group distinguishing two positions cannot respect all their
collision clauses. Copy the label at the first position into the untouched
second position, preserving every bit in the variable group. -/
theorem Respects.missing_collision {Q : Finset (Clause m)}
    {V : Finset (Variable m)} {a : Assignment m} (h : Respects Q V a)
    (G : SimpleGraph (Vertex m)) {i j : Position m}
    (hi : i ∈ positions V) (hj : j ∉ positions V) :
    ∃ x, IsInput G (clause G i j x x) ∧ clause G i j x x ∉ Q := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  let x : Vertex m := fun t => a (some (i, t))
  refine ⟨x, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, x, x, rfl⟩
    · exact ⟨j, i, hgt, x, x, by simp [clause, union_comm]⟩
  intro hq
  obtain ⟨t, ht⟩ := mem_positions.mp hi
  have hh : Hits V (clause G i j x x) :=
    ⟨_, ht, (bit_mem_vars _ _ _ _ _ _ _).mpr (Or.inl rfl)⟩
  let b : Assignment m
    | none => a none
    | some (k, l) => if k = j then x l else a (some (k, l))
  have hb : ∀ z ∈ V, b z = a z := by
    rintro (_ | ⟨k, l⟩) hz
    · rfl
    · have hkj : k ≠ j := fun e => hj (mem_positions.mpr ⟨l, e ▸ hz⟩)
      simp [b, hkj]
  have hi' : (fun t => b (some (i, t))) = x := by funext t; simp [b, x]
  have hj' : (fun t => b (some (j, t))) = x := by funext t; simp [b]
  have hs := h _ hq hh b hb
  simp [clause, sat_union, sat_mismatch, hi', hj'] at hs

/-- A cover by nonempty groups of input clauses and a background formula.
Each variable belongs to at most `Δ` variable groups, each of which admits
some assignment respecting the background formula. -/
structure Grouping (G : SimpleGraph (Vertex m)) (α β : Type) [Fintype β] (Δ : ℕ) where
  F : α → Finset (Clause m)
  Q : Finset (Clause m)
  V : β → Finset (Variable m)
  nonempty : ∀ u, (F u).Nonempty
  cover : ∀ C, IsInput G C ↔ C ∈ Q ∨ ∃ u, C ∈ F u
  overlap : ∀ z, (univ.filter (fun v => z ∈ V v)).card ≤ Δ
  respects : ∀ v, ∃ a, Respects Q (V v) a

namespace Grouping

variable {α β : Type} [Fintype β] (A : Grouping G α β Δ)

def adjacent (u : α) (v : β) : Prop :=
  ∃ C ∈ A.F u, Hits (A.V v) C

def respectful (u : α) (v : β) : Prop :=
  ∃ a, Respects A.Q (A.V v) a ∧ ∀ C ∈ A.F u, Forces (A.V v) a C

def boundary (S : Finset α) : Finset β :=
  univ.filter (fun v => ∃ u ∈ S, A.adjacent u v ∧ A.respectful u v ∧
    ∀ x ∈ S, A.adjacent x v → x = u)

/-- Positions used by a constraint group. -/
def P (u : α) : Finset (Position m) :=
  (A.F u).biUnion fun C => positions (vars C)

/-- Positions used by a variable group. -/
def R (v : β) : Finset (Position m) := positions (A.V v)

/-- Variable groups containing the selector bit. -/
def Y : Finset β := univ.filter (fun v => none ∈ A.V v)

private theorem input {u : α} {C : Clause m} (hc : C ∈ A.F u) : IsInput G C :=
  (A.cover C).mpr (Or.inr ⟨u, hc⟩)

private theorem touch {u : α} {v : β} {i : Position m}
    (hi : i ∈ A.P u) (hv : i ∈ A.R v) : A.adjacent u v := by
  obtain ⟨C, hc, hic⟩ := mem_biUnion.mp hi
  obtain ⟨b, hb⟩ := mem_positions.mp hv
  exact ⟨C, hc, _, hb, bit_of_position (A.input hc) hic b⟩

private theorem common_position {u : α} {v : β} {C : Clause m} (hc : C ∈ A.F u)
    (hy : v ∉ A.Y) (h : A.respectful u v) : ∃ i ∈ positions (vars C), i ∈ A.R v := by
  obtain ⟨a, _, hf⟩ := h
  obtain ⟨_ | ⟨i, t⟩, hvz, hcz⟩ := (hf C hc).hits (A.input hc)
  · exact (hy (mem_filter.mpr ⟨mem_univ _, hvz⟩)).elim
  · exact ⟨i, mem_positions.mpr ⟨t, hcz⟩, mem_positions.mpr ⟨t, hvz⟩⟩

private theorem frequency (i : Position m) :
    (univ.filter (fun v => i ∈ A.R v)).card ≤ m*Δ := by
  let D (b : Fin m) := univ.filter (fun v => some (i, b) ∈ A.V v)
  have hsub : univ.filter (fun v => i ∈ A.R v) ⊆ univ.biUnion D := by
    intro v hv
    obtain ⟨b, hb⟩ := mem_positions.mp (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  refine (card_le_card hsub).trans ?_
  simpa only [card_univ, Fintype.card_fin] using
    card_biUnion_le_card_mul univ D Δ (fun b _ => A.overlap (some (i, b)))

/-- A collision clause outside `Q` supplies a constraint group. Even a
respectful variable group containing the selector has to meet one of the
two positions, since collision clauses have no selector literal. -/
theorem collision {v : β} {i j : Position m} (hi : i ∈ A.R v) (hj : j ∉ A.R v) :
    ∃ u, i ∈ A.P u ∧ j ∈ A.P u ∧ ∀ w, A.respectful u w → i ∈ A.R w ∨ j ∈ A.R w := by
  obtain ⟨a, ha⟩ := A.respects v
  obtain ⟨x, hc, hn⟩ := ha.missing_collision G hi hj
  obtain ⟨u, hu⟩ := ((A.cover _).mp hc).resolve_left hn
  obtain ⟨t, _⟩ := mem_positions.mp hi
  refine ⟨u, mem_biUnion.mpr ⟨_, hu, mem_positions.mpr ⟨t, ?_⟩⟩,
    mem_biUnion.mpr ⟨_, hu, mem_positions.mpr ⟨t, ?_⟩⟩, ?_⟩
  · exact (bit_mem_vars _ _ _ _ _ _ _).mpr (Or.inl rfl)
  · exact (bit_mem_vars _ _ _ _ _ _ _).mpr (Or.inr rfl)
  · rintro w ⟨b, _, hf⟩
    obtain ⟨_ | ⟨k, t'⟩, hvz, hcz⟩ := (hf _ hu).hits hc
    · exact ((selector_mem_vars _ _ _ _ _).mp hcz rfl).elim
    · have hk : k ∈ A.R w := mem_positions.mpr ⟨t', hvz⟩
      rcases (bit_mem_vars G i j k x x t').mp hcz with rfl | rfl
      · exact Or.inl hk
      · exact Or.inr hk

private def pick (u : α) : Clause m := (A.nonempty u).choose

private theorem pick_mem (u : α) : A.pick u ∈ A.F u := (A.nonempty u).choose_spec

private def incidence : Incidence α β (Position m) m Δ where
  P := A.P
  W u := positions (vars (A.pick u))
  R := A.R
  Y := A.Y
  adjacent := A.adjacent
  respectful := A.respectful
  witness_sub u := fun _ hi => mem_biUnion.mpr ⟨_, A.pick_mem u, hi⟩
  witness_card u := positions_card (A.input (A.pick_mem u))
  selector_card := A.overlap none
  frequency i := by
    rw [filter_congr_decidable univ (fun v => i ∈ A.R v) _]
    exact A.frequency i
  touch := A.touch
  witness := fun {u _} => A.common_position (A.pick_mem u)
  collision := by
    intro v i j hi hj
    obtain ⟨u, hiu, hju, h⟩ := A.collision hi hj
    exact ⟨u, hiu, hju, fun w _ => h w⟩

private theorem boundary_eq (S : Finset α) : A.incidence.boundary S = A.boundary S := by
  ext v
  rw [Incidence.mem_boundary, boundary, mem_filter, and_iff_right (mem_univ _)]
  rfl

/-- The background clauses together with any at most `s` left groups have
a common satisfying assignment. -/
def LocallySat (s : ℕ) : Prop :=
  ∀ S : Finset α, S.card ≤ s → ∃ a : Assignment m,
    (∀ C ∈ A.Q, Sat a C) ∧ ∀ u ∈ S, ∀ C ∈ A.F u, Sat a C

def Expands (s : ℕ) (δ ξ : ℝ) : Prop :=
  ∀ S : Finset α, 1 ≤ S.card → S.card ≤ s →
    δ * S.card - ξ ≤ ((A.boundary S).card : ℝ)

variable [Fintype α]

theorem scale_lt_card (hg : Unsat G) (hlocal : A.LocallySat s) : s < Fintype.card α := by
  by_contra! hn
  obtain ⟨a, hq, hf⟩ := hlocal univ (by simpa using hn)
  apply hg
  refine ⟨a, fun C hC => ?_⟩
  rcases (A.cover C).mp hC with h | ⟨u, hu⟩
  · exact hq _ h
  · exact hf u (mem_univ _) _ hu

/-- The small boundary exists for every graph, at every admissible scale. -/
theorem cap (hs : 1 ≤ s) (hα : s ≤ Fintype.card α) :
    ∃ S : Finset α, s ≤ 2*S.card ∧ S.card ≤ s ∧ (A.boundary S).card ≤ (2*m+1)*Δ := by
  simpa only [A.boundary_eq] using A.incidence.cap hs hα

theorem expansion_cap_of_card {δ ξ : ℝ} (hs : 1 ≤ s) (hα : s ≤ Fintype.card α)
    (hΔ : 0 < Δ) (hδ : 0 ≤ δ) (hexp : A.Expands s δ ξ) :
    (δ*s - 2*ξ) / (2*Δ) ≤ 2*(m:ℝ)+1 := by
  refine A.incidence.expansion_cap hs hα hΔ hδ ?_
  intro S hl hu
  rw [A.boundary_eq]
  exact hexp S hl hu

/-- On an unsatisfiable binary Ramsey formula, local satisfiability and
respectful boundary expansion give at most the original input width as the
normalized expansion parameter. -/
theorem expansion_cap {δ ξ : ℝ} (hs : 1 ≤ s) (hg : Unsat G)
    (hlocal : A.LocallySat s) (hΔ : 0 < Δ) (hδ : 0 ≤ δ) (hexp : A.Expands s δ ξ) :
    (δ*s - 2*ξ) / (2*Δ) ≤ 2*(m:ℝ)+1 :=
  A.expansion_cap_of_card hs (A.scale_lt_card hg hlocal).le hΔ hδ hexp

end Grouping
end Ramsey.Boundary
