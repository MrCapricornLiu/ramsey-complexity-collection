module
public import Ramsey.Transversal.ClauseGoal
public import Ramsey.Mass.Link

/-! # Original clauses at fixed and free selectors

Choose one request for each member of the input family. For a prescribed
selector, only the active requests need to be filled. The two active
families intersect only on collisions. Their overlap costs at most
`(3*m)^2 * 2^m`, which fits in the slack obtained by using a slightly
larger constant in the total expense bound.
-/

@[expose] public section
noncomputable section
open Finset BinaryRamsey Filter
open scoped Classical BigOperators
namespace Ramsey.Transversal
namespace ClauseProof

variable {m : ℕ} {g : RG m} {C C' : ℝ} {U : Finset (Clause m)}
  {Q : Core.Requests (Position m) (Vertex m) U}

/-- The total expense omits the nonnegative terms with equal positions. -/
private theorem avoids
    (h : ∀ D : Positions m → Positions m → Vert m → Vert m → Prop,
      Admissible g D → expense (weight D) univ ≤ 2*C*m^2 → ∃ x, Solution D x)
    (s : Bool) : Mass.Avoids g s (2*C*m^2) := by
  intro D hs hd hb
  refine h D ⟨fun i j x y => ⟨hs i j x y, hs j i y x⟩,
    fun i j _ => ⟨.refl _, .refl _, s, hd i j⟩⟩ ?_
  rw [sum_comm] at hb
  refine le_trans ?_ hb
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold weight
  split
  · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  · exact le_rfl

private def records (g : RG m) (Q : Core.Requests (Position m) (Vertex m) U) : Prop :=
  ∀ X : U, X.val = clause (simple g) (Q.first X) (Q.second X) (Q.left X) (Q.right X)

/-- Index by actual clauses, choosing a single description for each. -/
private theorem requests (hU : ∀ X ∈ U, IsInput (simple g) X) :
    ∃ Q : Core.Requests (Position m) (Vertex m) U, records g Q := by
  have h (X : U) : ∃ i j x y, i ≠ j ∧ X.val = clause (simple g) i j x y := by
    obtain ⟨i, j, hij, x, y, h⟩ := hU X.val X.property
    exact ⟨i, j, x, y, hij.ne, h⟩
  choose i j x y hn he using h
  exact ⟨⟨i, j, x, y, hn⟩, he⟩

private def active (g : RG m) (Q : Core.Requests (Position m) (Vertex m) U) (s : Bool) :
    Finset U :=
  {X | Q.left X = Q.right X ∨ edge g (Q.left X) (Q.right X) ≠ s}

/-- A clause active at both selectors is determined by the two chosen
positions and their common label. -/
private theorem active_count (hq : records g Q) :
    #(active g Q false) + #(active g Q true) ≤ U.card + (3*m)*(3*m)*2^m := by
  let T := active g Q false ∩ active g Q true
  have he (X : U) (hX : X ∈ T) : Q.left X = Q.right X := by
    obtain ⟨hf, ht⟩ := mem_inter.mp hX
    rcases Bool.eq_false_or_eq_true (edge g (Q.left X) (Q.right X)) with h | h
    · exact ((mem_filter.mp ht).2).resolve_right (fun h' => h' h)
    · exact ((mem_filter.mp hf).2).resolve_right (fun h' => h' h)
  have hinj : #T ≤ #(univ : Finset (Position m × Position m × Vertex m)) := by
    refine card_le_card_of_injOn (fun X => (Q.first X, Q.second X, Q.left X))
      (fun _ _ => mem_univ _) ?_
    intro X hX Y hY h
    obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj h
    obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂₃
    apply Subtype.ext
    rw [hq X, hq Y, ← he X hX, ← he Y hY, h₁, h₂, h₃]
  rw [← card_union_add_card_inter]
  apply Nat.add_le_add
  · simpa only [Fintype.card_coe] using card_le_univ (active g Q false ∪ active g Q true)
  · simpa [T, Position, Vertex, mul_assoc] using hinj

/-- Any clause falsified by this assignment would be an active request. -/
private theorem fixed_selector (hq : records g Q) {s : Bool} (ha : Mass.Avoids g s (2*C*m^2))
    (hn : ((active g Q s).card : ℝ) ≤ C*m^2*((2:ℝ)^m)^2) :
    ∃ a : Assignment m, a none = s ∧ ∀ X ∈ U, Sat a X := by
  let R := active g Q s
  let P : Core.Requests (Position m) (Vertex m) R :=
    ⟨fun r => Q.first r.val, fun r => Q.second r.val, fun r => Q.left r.val,
      fun r => Q.right r.val, fun r => Q.ne r.val⟩
  have hb : 2 * (Fintype.card R : ℝ) / ((2:ℝ)^m)^2 ≤ 2*C*m^2 := by
    rw [Fintype.card_coe, div_le_iff₀ (by positivity)]
    unfold R
    linarith only [hn]
  obtain ⟨f, hf⟩ := ha.fill P hb
  let a : Assignment m := fun z => z.elim s (fun t => f t.1 t.2)
  refine ⟨a, rfl, ?_⟩
  intro X hX
  let r : U := ⟨X, hX⟩
  change Sat a r.val
  rw [hq r]
  by_contra h
  obtain ⟨hx, hy, hbad⟩ := (sat_clause g a _ _ _ _).mp h
  have hr : r ∈ R := mem_filter.mpr ⟨mem_univ _, hbad⟩
  obtain ⟨hne, hcol⟩ := hf ⟨r, hr⟩ hx hy
  exact hbad.elim hne (fun h' => h' hcol)

private theorem small (ha : ∀ s, Mass.Avoids g s (2*C'*m^2))
    (hle : C ≤ C') (hgap : 9 ≤ 2*(C'-C)*(2:ℝ)^m) : SmallFamilies (simple g) C := by
  intro U hU
  obtain ⟨Q, hq⟩ := requests hU
  constructor
  · intro hn s
    apply fixed_selector hq (ha s)
    have hk : ((active g Q s).card : ℝ) ≤ U.card := by
      exact_mod_cast (card_le_univ (active g Q s)).trans_eq (Fintype.card_coe U)
    exact hk.trans (hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (sq_nonneg _)))
  · intro hn
    have hc : ((active g Q false).card : ℝ) + (active g Q true).card ≤
        U.card + (3*(m:ℝ))*(3*m)*2^m := by exact_mod_cast active_count hq
    have hd := mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ (m:ℝ)^2 * 2^m)
    have hex : ∃ s, ((active g Q s).card : ℝ) ≤ C'*m^2*((2:ℝ)^m)^2 := by
      by_contra! h
      linarith only [hn, hc, hd, h false, h true]
    obtain ⟨s, hs⟩ := hex
    obtain ⟨a, _, hs'⟩ := fixed_selector hq (ha s) hs
    exact ⟨a, hs'⟩

/-- The two graph averages may use different instances for the same finite set. -/
private theorem failure_le {α : Type} {i j : Fintype α} {P Q : α → Prop}
    (h : ∀ x, Q x → P x) :
    (@univ α i).expect (fun x => flag (¬ P x)) ≤ (@univ α j).expect (fun x => flag (¬ Q x)) := by
  rw [Subsingleton.elim j i]
  exact expect_le_expect fun x _ => flag_mono (mt (h x))

end ClauseProof

/-- A single total expense event suffices for every labeling and both selectors. -/
theorem clause_bound (ht : TotalGoal) : ClauseGoal := by
  intro C hC hlt
  obtain ⟨C', hgap, hlt'⟩ := _root_.exists_between hlt
  have hpow : Tendsto (fun m : ℕ => 2*(C'-C)*(2:ℝ)^m) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [ht C' (hC.trans hgap.le) hlt',
    hpow.eventually (eventually_ge_atTop 9), eventually_ge_atTop 1] with m hm he hm'
  have : Nonempty (Positions m) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega)
  have htot := hm (Vertex m) (by simp [Vertex])
  rw [← expect_simple]
  refine le_trans ?_ htot
  refine ClauseProof.failure_le ?_
  intro g hg u
  rw [reindex_simple]
  refine ClauseProof.small ?_ hgap.le he
  intro s
  exact (ClauseProof.avoids (hg (Positions m) (by rw [Fintype.card_fin])) s).relabel u rfl

end Ramsey.Transversal
