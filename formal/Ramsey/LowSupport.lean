module
public import Ramsey.Limitation

@[expose] public section

/-! # The low-degree distribution on labeled simple graphs

Take the pushforward of the uniform law on directed matrices with bounded
section degrees under XOR symmetrization. Every fixed small tuple induces a
uniform simple graph. On the Ramsey outcomes in the support, failure of the
binary tests depends only on the labeled graph, so it holds for every matrix
representing that graph.
-/

noncomputable section
open Function
open scoped BigOperators Classical
namespace Ramsey.Parity

set_option synthInstance.maxSize 1024

variable {m d k : ℕ}

/-- XOR symmetrization of a sample. -/
def lowSimple (w : LowSample m d) : SimpleGraph (Vert m) := simple w.val

/-- The image of the finite sampling space. -/
def lowSupport (m d : ℕ) : Set (SimpleGraph (Vert m)) :=
  Set.range (fun w : LowSample m d => lowSimple w)

/-- The image consists exactly of the graphs of positive probability. -/
theorem mem_lowSupport_iff (G : SimpleGraph (Vert m)) :
    G ∈ lowSupport m d ↔ 0 < (𝔼 w : LowSample m d, flag (lowSimple w = G)) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact Finset.expect_pos' (fun _ _ => flag_nonnegative _)
      ⟨w, Finset.mem_univ _, by simp [flag]⟩
  · intro h
    by_contra hn
    have hf (w : LowSample m d) : lowSimple w ≠ G := fun he => hn ⟨w, he⟩
    simp [flag, hf] at h

/-- For every prescribed tuple of distinct vertices, the induced graph
on the tuple indices has the uniform law on labeled simple graphs. -/
theorem uniform_low_simple (x : Fin k → Vert m) (hx : Injective x) (hd : k ≤ 2^d)
    (f : SimpleGraph (Fin k) → ℝ) :
    (𝔼 w : LowSample m d, f ((lowSimple w).comap x)) = 𝔼 G, f G :=
  (uniform_low x hx hd (fun g => f (simple g))).trans (expect_simple f)

private theorem clique_free_tuple {V : Type} (G : SimpleGraph V) (k : ℕ) :
    G.CliqueFree k ↔ ¬∃ x : Fin k ↪ V, ∀ i j, i ≠ j → G.Adj (x i) (x j) := by
  rw [← not_iff_not, not_not, SimpleGraph.not_cliqueFree_iff_top_isContained,
    SimpleGraph.isContained_iff_exists_le_comap]
  exact exists_congr fun x => ⟨fun h _ _ hij => h hij, fun h i j hij => h i j hij⟩

/-- Bridge the tuple event to the usual clique and independent set predicates. -/
theorem no_homogeneous_iff {V : Type} (g : BitsGraph V) (k : ℕ) :
    (simple g).CliqueFree k ∧ (simple g).IndepSetFree k ↔ ¬RamseyBad (Fin k) g := by
  rw [← SimpleGraph.cliqueFree_compl, clique_free_tuple, clique_free_tuple]
  constructor
  · rintro ⟨hc, hi⟩ ⟨x, y, hx, he⟩
    cases y
    · refine hi ⟨⟨x, hx⟩, fun i j hij => (SimpleGraph.compl_adj _ _ _).mpr ⟨hx.ne hij, ?_⟩⟩
      exact fun ha => Bool.false_ne_true ((he i j hij).symm.trans ((simple_adj _ _ _).mp ha))
    · exact hc ⟨⟨x, hx⟩, fun i j hij => (simple_adj _ _ _).mpr (he i j hij)⟩
  · intro h
    constructor
    · rintro ⟨x, hx⟩
      exact h ⟨x, true, x.injective, fun i j hij => (simple_adj _ _ _).mp (hx i j hij)⟩
    · rintro ⟨x, hx⟩
      refine h ⟨x, false, x.injective, fun i j hij => Bool.eq_false_iff.mpr ?_⟩
      exact fun he => ((SimpleGraph.compl_adj _ _ _).mp (hx i j hij)).2
        ((simple_adj _ _ _).mpr he)

/-- The same first moment estimate holds for the simple graph law. -/
theorem low_simple_first (hm : 2 ≤ m) (hd : 3*m ≤ 2^d) :
    (𝔼 w : LowSample m d, flag (¬((lowSimple w).CliqueFree (3*m) ∧
      (lowSimple w).IndepSetFree (3*m)))) ≤ (1/2:ℝ)^m := by
  simp only [lowSimple, no_homogeneous_iff, not_not]
  exact low_first hm hd

/-- A Ramsey graph in the image of this very sampling map. -/
theorem low_support_exists (hm : 2 ≤ m) (hd : 3*m ≤ 2^d) :
    ∃ G ∈ lowSupport m d, G.CliqueFree (3*m) ∧ G.IndepSetFree (3*m) := by
  by_contra hn
  have hbad (w : LowSample m d) :
      ¬((lowSimple w).CliqueFree (3*m) ∧ (lowSimple w).IndepSetFree (3*m)) :=
    fun h => hn ⟨_, ⟨w, rfl⟩, h⟩
  have h := low_simple_first hm hd
  simp only [flag, hbad, Fintype.expect_const] at h
  exact (pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by omega : m ≠ 0)).not_ge h

/-- The degree restriction on adjacency columns holds for all representatives,
even if the directed matrix itself has high section degrees. -/
theorem low_support_degree {G : SimpleGraph (Vert m)} (hG : G ∈ lowSupport m d)
    (g : RG m) (hg : simple g = G) : LowGraph d g := by
  obtain ⟨w, rfl⟩ := hG
  have he : edge g = edge w.val := by
    funext x y
    rw [Bool.eq_iff_iff, ← simple_adj, ← simple_adj, hg]
    rfl
  unfold LowGraph
  rw [he]
  exact sample_low w

/-- Every admissible test fails for the fixed vertex labeling. -/
theorem low_support_fails (hd : 0 < d) {G : SimpleGraph (Vert m)}
    (hG : G ∈ lowSupport m d) (hc : G.CliqueFree (3*m)) (hi : G.IndepSetFree (3*m))
    (g : RG m) (hg : simple g = G) (a b : ℕ) (hb : d ≤ b/32)
    (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a) (hp : Injective p) :
    ¬Tested K e p g := by
  have hn : ¬RamseyBad (Positions m) g := by
    apply (no_homogeneous_iff g (3*m)).mp
    rw [hg]
    exact ⟨hc, hi⟩
  exact low_fails (low_support_degree hG g hg) hn e p hp (by omega) hb

/-- Taking exactly the ceiling logarithm of the number of positions for
the prefix leaves enough free bits. Both choices required by a test exist. -/
theorem low_test_parameters (hm : 363 ≤ m) :
    leftBits m ≤ rightBits m / 32 ∧
    Nonempty (Fin (leftBits m) ⊕ Fin (rightBits m) ≃ Fin m) ∧
    Nonempty (Positions m ↪ Vert (leftBits m)) := by
  have exp (n : ℕ) (hn : 11 ≤ n) : 99*n + 96 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [pow_succ]
      omega
  have h : leftBits m ≤ m/33 := Nat.clog_le_of_le_pow
    ((show 3*m ≤ 99*(m/33) + 96 by omega).trans (exp _ (by omega)))
  refine ⟨?_, prefix_exists (by omega)⟩
  unfold rightBits
  omega

/-- Joint statement on simple graphs. The uniform marginals, first moment,
support obstruction and existence assertion use the very same sampling map.
The last conjunct gives a nonvacuous choice of test parameters. -/
theorem low_support (hm : 4 ≤ m) :
    let d := Nat.clog 2 (3*m)
    Nonempty (Positions m ↪ Vert m) ∧
    (∀ x : Positions m → Vert m, Injective x → ∀ f : SimpleGraph (Positions m) → ℝ,
      (𝔼 w : LowSample m d, f ((lowSimple w).comap x)) = 𝔼 G, f G) ∧
    (𝔼 w : LowSample m d, flag (¬((lowSimple w).CliqueFree (3*m) ∧
      (lowSimple w).IndepSetFree (3*m)))) ≤ (1/2:ℝ)^m ∧
    (∀ G ∈ lowSupport m d, G.CliqueFree (3*m) → G.IndepSetFree (3*m) →
      ∀ g : RG m, simple g = G → ∀ a b : ℕ, d ≤ b/32 →
        ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a),
          Injective p → ¬Tested K e p g) ∧
    (∃ G ∈ lowSupport m d, G.CliqueFree (3*m) ∧ G.IndepSetFree (3*m)) ∧
    (363 ≤ m → d ≤ (m-d)/32 ∧ Nonempty (Fin d ⊕ Fin (m-d) ≃ Fin m) ∧
      Nonempty (Positions m ↪ Vert d)) := by
  have size : 3*m ≤ 2^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      rw [pow_succ]
      omega
  let d := Nat.clog 2 (3*m)
  have hd : 3*m ≤ 2^d := Nat.le_pow_clog (by decide) _
  have hp : 0 < d := Nat.clog_pos (by decide) (by omega)
  refine ⟨?_, fun x hx f => uniform_low_simple x hx hd f, low_simple_first (by omega) hd,
    fun _ hG hc hi => low_support_fails hp hG hc hi, low_support_exists (by omega) hd,
    fun h => low_test_parameters h⟩
  apply Function.Embedding.nonempty_of_card_le
  simpa [Positions, Vert] using size

end Ramsey.Parity
