module
public import Ramsey.Transversal.ScalesNumbers
public import Ramsey.Transversal.TotalGoal
public import Ramsey.Transversal.Wide

/-! # One reservoir event per list length

The test at length 2^r gives both completion in the full graph and a
positive solution count on all lists of that length. There are at most m
lengths, each contributing at most 1/m² to the failure probability.
-/

@[expose] public section
noncomputable section
open Real Finset Filter
open scoped Classical BigOperators
namespace Ramsey.Transversal
namespace ScalesProof

theorem good {V : Type} [Fintype V] {g : BitsGraph V} {m r K T : ℕ}
    {b η c L κ u δ ρ U : ℝ} (hm : 0 < m) (hr : r ≤ m) (hc : 0 ≤ c)
    (hn : 2^r ≤ Fintype.card V) (hk : ((100000*m^5:ℕ):ℝ) ≤ ((2^r:ℕ):ℝ)^b)
    (hE : ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ ((2^r:ℕ):ℝ)^b →
      Enough (2^r) k K T η c L κ u δ ρ U)
    (ht : ∀ s, UniformTests (reservoir g s) K T δ) : scaleGood g m r c := by
  have E := hE (100000*m^5) (show 0 < 100000*m^5 by positivity) hk
  have hK : K ≤ 2^r := (Nat.le_mul_of_pos_left K (by decide : 0 < 2)).trans E.room
  refine ⟨⟨K, δ, E.ctrl.size, hK, E.ctrl.prec, accuracy hm hr E.ctrl, ?_⟩, ?_⟩
  · intro I _ D ha i j hij
    obtain ⟨a, b, s, h⟩ := ha.2 i j hij
    refine fill (H := fun x y => reservoir g s (a x) (b y))
      E.ctrl.size (hK.trans hn) E.ctrl.prec E.accuracy ?_ h
    exact fun f f' => ht s (f.trans a.toEmbedding) (f'.trans b.toEmbedding)
  · intro I _ _ hi D ha hd
    have hcount : PlentifulIn (Fin (2^r)) g b η c := by
      refine plentiful_on_tests (L := L) (κ := κ) (u := u) (ρ := ρ) (U := U) hc ?_ ht
      simpa only [Fintype.card_fin] using hE
    have hi' : (Fintype.card I:ℝ) ≤ (Fintype.card (Fin (2^r)):ℝ)^b := by
      rw [Fintype.card_fin]
      exact le_trans (by exact_mod_cast hi.trans (positions hm)) hk
    have hnum := hcount I hi' D ha hd
    have hpos : 0 < (number D:ℝ) :=
      lt_of_lt_of_le (by rw [Fintype.card_fin]; positivity) hnum
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < number D by exact_mod_cast hpos)
    exact ⟨x, (mem_filter.mp hx).2⟩

end ScalesProof

theorem scales : ScaleGoal := by
  intro p c hc hc'
  have hcost : c < threshold (1/2) := by norm_num [threshold]; exact hc'
  obtain ⟨b, hb, h⟩ := wide_asymptotic (1/2) c (by norm_num) (by norm_num) hc.le hcost
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h p)
  filter_upwards [ScalesProof.range_bounds p M hb] with m hm
  obtain ⟨hm, hbounds⟩ := hm
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  intro V _ hV
  let bad (i : Fin m) (g : BitsGraph V) := m ≤ p*(i.val+1) ∧ ¬ scaleGood g m (i.val+1) c
  calc
    _ ≤ Fintype.card (Fin m) * (1/(m:ℝ)^2) := by
      apply flag_union_bound _ bad
      · intro g hbad
        by_contra hmiss
        apply hbad
        intro r hr₁ hr₂ hr₃
        by_contra hfail
        have hi : r - 1 < m := by omega
        have he : r - 1 + 1 = r := by omega
        exact hmiss ⟨⟨r-1, hi⟩, by simpa only [bad, he] using And.intro hr₃ hfail⟩
      intro i
      let r := i.val+1
      have hr : r ≤ m := i.isLt
      change (𝔼 g : BitsGraph V, flag (m ≤ p*r ∧ ¬ scaleGood g m r c)) ≤ _
      by_cases hpr : m ≤ p*r
      · obtain ⟨hn, hm₂, hk⟩ := hbounds r hpr
        obtain ⟨K, T, L, κ, u, δ, ρ, U, hfail, hE⟩ := hM (2^r) hn
        have hnV : 2^r ≤ Fintype.card V := by
          rw [hV]
          exact Nat.pow_le_pow_right (by decide) hr
        have hVp : Fintype.card V ≤ (2^r)^p := by
          rw [hV, ← pow_mul, mul_comm r p]
          exact Nat.pow_le_pow_right (by decide) hpr
        have E := hE 1 le_rfl (by
          rw [Nat.cast_one]
          exact one_le_rpow (by exact_mod_cast Nat.one_le_pow r 2 (by decide)) hb.le)
        simp only [hpr, true_and]
        refine le_trans (DenseProof.transfer reservoir_bound
          (fun g : BitsGraph V => scaleGood g m r c) E hnV (hfail _ hnV hVp) ?_) ?_
        · exact fun _ ht => ScalesProof.good hm hr hc.le hnV hk hE ht
        · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm₂)
      · apply expect_le univ_nonempty
        intro g _
        simp only [hpr, false_and, flag, ite_false]
        positivity
    _ = _ := by rw [Fintype.card_fin]; field_simp

end Ramsey.Transversal
