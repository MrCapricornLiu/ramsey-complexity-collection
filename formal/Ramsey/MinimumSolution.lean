module
public import Ramsey.MinimumNumbers
public import Ramsey.TreeSolution
public import Ramsey.CubeUpper
public import Ramsey.Article

@[expose] public section

/-! # The optimal orders for all fixed proof systems on one event -/

noncomputable section
open scoped Classical BigOperators
open Filter Topology Ramsey
namespace BinaryRamsey.Minimum

set_option synthInstance.maxSize 1024
variable {m a q : ℕ}

theorem of_article {G : SimpleGraph (Vertex m)} (h : Article G)
    (ha : 1 ≤ a) (hq : 2 ≤ q) (hm : 2^73 ≤ m) (ha' : a ≤ m)
    (hq' : 8*Blocks.constant q ≤ m) (hw : (q-1)*a ≤ m)
    (hx : 3 ≤ rate a q * (m:ℝ)^2) : Costs a q (rate a q) G := by
  obtain ⟨hu,⟨n,hn,⟨π⟩⟩,lower,fields,other⟩ := h
  have hm' : 1 ≤ m := by omega
  have hn' : n ≤ 3*2^(3*m*m+1) := Nat.le_of_succ_le hn.le
  have parity (t) (P : Refutation G t) := parity_cost ha hq (lower t P)
  refine ⟨hu, nodes hm' ?_ (n:=n) ⟨π⟩ hn', ?_, ?_⟩
  · exact fun t pt => parity t (Classical.choice pt)
  · obtain ⟨k,hk,tree⟩ := ParityTree.upper m G hu
    refine nodes hm' (fun t tr => parity t (ParityTree.postorder tr).choose)
      (n:=k) tree (Nat.le_of_succ_le hk.le)
  intro g hg
  subst G
  obtain ⟨pc,aff,prod⟩ := other g rfl
  refine ⟨nodes hm' ?_ (n:=n) ⟨affineProof g π⟩ hn',?_,?_,?_⟩
  · exact fun t pt => parity_cost ha hq (aff t (Classical.choice pt))
  · intro F _
    obtain ⟨hp,hl⟩ := pc F
    refine between (n:=3*m*m+1) (fun t ht => (degree (by omega : 2^23 ≤ m)).trans
      (Nat.cast_le.mpr (hl t ht))) hp ?_
    exact_mod_cast (by nlinarith : 3*m*m+1 ≤ 4*m^2)
  · obtain ⟨⟨k,hk,P,hP⟩,cost⟩ := prod hm a ha
    refine nodes (n:=P.used.card) hm' ?_ ⟨k,P,rfl⟩ (hP.trans (Nat.le_of_succ_le hk.le))
    rintro t ⟨l,D,rfl⟩
    exact product_cost hx ((cost l D).1 ha')
  · intro F _ _ he
    obtain ⟨k,hk,P⟩ := hu.equations_complete F g ha
    refine nodes (n:=k) hm' ?_ P (by omega)
    intro t ht
    subst q
    exact equation_cost hx (fields g rfl F a t ha hw hq' (.inl ht))

theorem eventually_finite (ha : 1 ≤ a) (hq : 2 ≤ q) :
    ∀ᶠ m : ℕ in atTop,
      (𝔼 G : SimpleGraph (Vertex m), flag (¬∀ u : Equiv.Perm (Vertex m),
        Costs a q (rate a q) (reindex u G))) ≤ 2*(1/2:ℝ)^m := by
  filter_upwards [eventually_ge_atTop (2^73 : ℕ), eventually_ge_atTop a,
    eventually_ge_atTop (8 * Blocks.constant q), eventually_ge_atTop ((q-1)*a),
    eventually_large (rate_pos ha hq)] with m hm ha' hq' hw hx
  have hh : (m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast (show m ≤ m^2 by nlinarith)
  have hlarge := hx.trans (mul_le_mul_of_nonneg_left hh (rate_pos ha hq).le)
  refine le_trans (Finset.expect_le_expect ?_) (article (by omega : 2^23 ≤ m))
  exact fun G _ => flag_mono fun bad ok => bad
    (fun u => of_article (ok u) ha hq hm ha' hq' hw hlarge)

theorem limit (ha : 1 ≤ a) (hq : 2 ≤ q) :
    Tendsto (success a q (rate a q)) atTop (𝓝 1) := by
  let good (m : ℕ) (G : SimpleGraph (Vertex m)) :=
    ∀ u : Equiv.Perm (Vertex m), Costs a q (rate a q) (reindex u G)
  let bad (m : ℕ) := 𝔼 G, flag (¬good m G)
  have hb : Tendsto bad atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    have hlim : Tendsto (fun m : ℕ => (2:ℝ)*(1/2)^m) atTop (𝓝 0) := by
      simpa using hpow.const_mul 2
    exact squeeze_zero' (Eventually.of_forall fun _ =>
      Finset.expect_nonneg (fun _ _ => flag_nonnegative _)) (eventually_finite ha hq) hlim
  have hs : success a q (rate a q) = fun m => 1 - bad m := by
    funext m
    unfold success bad
    calc
      _ = 𝔼 G : SimpleGraph (Vertex m), (1 - flag (¬ good m G)) := by
        apply Finset.expect_congr rfl
        intro G _
        by_cases h : ∀ u : Equiv.Perm (Vertex m), Costs a q (rate a q) (reindex u G)
        · rw [ite_eq_left h, show flag (¬good m G) = 0 from ite_eq_right (not_not.mpr h)]
          simp
        · rw [ite_eq_right h, show flag (¬good m G) = 1 from ite_eq_left h]
          norm_num
      _ = _ := by rw [Finset.expect_sub_distrib,Fintype.expect_const]
  rw [hs]
  simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub hb

theorem joint : Goal :=
  fun a q ha hq => ⟨rate a q,rate_pos ha hq,limit ha hq⟩

end BinaryRamsey.Minimum
