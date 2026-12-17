module
public import Ramsey.Article
public import Ramsey.EditEps

@[expose] public section

/-! # Simultaneous resilience in the proof measures of the article -/

noncomputable section
open scoped BigOperators Classical
open Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024
variable {m b q w : ℕ} {ε δ : ℝ}

def fieldCoefficient (δ : ℝ) (q w : ℕ) :=
  (δ / (64*(Blocks.constant q:ℝ)))^w * δ / (4*(Blocks.constant q:ℝ)*w)

theorem robust_scale (hq : 2 ≤ q) (hc : 8 * Blocks.constant q ≤ b)
    (hw : 1 ≤ w) (hw' : w ≤ b) (hb : 512 ≤ b) (hm : 8*b ≤ m)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : δ*(m:ℝ)^2 ≤ (b:ℝ)^2) :
    let t := b^2/(Blocks.constant q*w)
    let z := δ/(64*(Blocks.constant q:ℝ))
    Blocks.Scale m b q w t z ∧ fieldCoefficient δ q w * (m:ℝ)^2 ≤ z^w*t/2 := by
  intro t z
  let c := Blocks.constant q
  change 8*c ≤ b at hc
  have hq' : 1 ≤ q^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc' : 2^70 ≤ c := Nat.le_mul_of_pos_right _ hq'
  have hc₁ : 1 ≤ c := by omega
  obtain ⟨hlo,hhi,hh⟩ : b^2 ≤ 2*(c*(t*w)) ∧ c*(t*w) ≤ b^2 ∧ 4*b ≤ t*w :=
    Blocks.rounding hc₁ hc hw hw'
  have hr : δ*(m:ℝ)^2 ≤ 2*((c:ℝ)*(↑t*w)) := hs.trans (by exact_mod_cast hlo)
  have hz : 0 < (c:ℝ) := by positivity
  have hz' : 0 < z := by change 0 < δ/(64*(c:ℝ)); positivity
  refine ⟨⟨hw,?_,?_,?_,hz',?_,?_⟩,?_⟩
  · exact (show 2*b ≤ t*w by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  · have ht := suffix_degree hb
    have h₁ : 2^70*(q*(q*(t*w))) ≤ b^2 := by
      simpa only [c,Blocks.constant,sq,Nat.mul_assoc] using hhi
    have h₂ : 1 ≤ b^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · have h₁ := (Nat.mul_le_mul_right (t*w) hc').trans hhi
    have h₂ : b^2 ≤ 3*m*b := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · change δ/(64*(c:ℝ)) ≤ 1/4
    have h : (1:ℝ) ≤ c := by exact_mod_cast hc₁
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hmb : 3*(m:ℝ)*b ≤ 3*(m:ℝ)^2 := by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show b ≤ m by omega)) (by positivity)
    change 8*(δ/(64*(c:ℝ)))*(3*(m:ℝ)*b) ≤ ↑(t*w)
    rw [Nat.cast_mul]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hmb hδ.le,hr,show 0 ≤ δ*(m:ℝ)^2 by positivity]
  · change z^w*δ/(4*(c:ℝ)*w)*(m:ℝ)^2 ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring)

/-- The edited graph may have a large homogeneous set. Thus we assert
lower bounds for all refutations, with no unsatisfiability conjunct. -/
def EditedArticle (ε : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  let δ := ε^2/256
  let b := ⌊ε*(m:ℝ)/8⌋₊
  ∀ H : SimpleGraph (Vertex m), Edit ⌊((2:ℝ)^m)^(2-ε)⌋₊ G H →
    ∀ u : Equiv.Perm (Vertex m), ∀ g : RG m, simple g = reindex u H →
      (∀ (F : Type) [Field F] (D : ℕ), PC (ramseyInputs (Positions m) F g) D 1 →
        δ/512 * (m:ℝ)^2 ≤ D) ∧
      (∀ n, Parity.Refutation (Parity.leaf (Positions m) g) n →
        Real.exp ((δ/4096)^2/64 * (m:ℝ)^2) ≤ 2*(n:ℝ)) ∧
      (∀ a, 1 ≤ a → a ≤ m → ∀ n, ∀ π : Parity.ProductProof (Parity.leaf (Positions m) g) a n,
        Real.exp ((δ/2^76)^a * δ / (2^72*(a:ℝ)) * (m:ℝ)^2) ≤ 4*(π.used.card:ℝ)) ∧
      (∀ (F : Type) [Field F] [Fintype F] (d n : ℕ),
        let q := Fintype.card F
        let w := (q-1)*d
        1 ≤ d → w ≤ b → 8*Blocks.constant q ≤ b →
          ResPC (ramseyInputs (Positions m) F g) d n →
            Real.exp (fieldCoefficient δ q w * (m:ℝ)^2) ≤ 4*(n:ℝ))

theorem article_edits (hp : 0 < ε) (he : ε ≤ 1) (hlarge : 2^81/ε^2 ≤ (m:ℝ)) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬EditedArticle ε G)) ≤ (1/2:ℝ)^m := by
  let δ := ε^2/256
  let b := ⌊ε*(m:ℝ)/8⌋₊
  obtain ⟨hm,hk,hs,hed⟩ := suffix_bounds hp he hlarge
  change 2^73*m ≤ b^2 at hk
  change 8*b ≤ m at hm
  have hmpos : 0 < m := by
    have h : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hlarge
    exact_mod_cast h
  have hb : 512 ≤ b := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_left h.le 2
    omega
  refine le_trans (Finset.expect_le_expect fun G _ => flag_mono ?_)
    (resilience_tests hb hm (by omega))
  rintro hbad ⟨hgood,e,htest⟩
  apply hbad
  intro H hGH u g hg
  have h := edit_of_event hp he (le_refl 1) (by omega) hlarge hgood H hGH u g hg
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro a ha ha' n π
    obtain ⟨D,_⟩ := π.dictionary
    exact (edit_of_event hp he ha ha' hlarge hgood H hGH u g hg).2.2 _ _ D
  · intro F _ _ d n q w hd hw hc π
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hw' : 1 ≤ w := Nat.mul_pos (by omega : 0 < q - 1) hd
    have hδ : 0 < δ := by unfold δ; positivity
    have hδ' : δ ≤ 1 := by unfold δ; nlinarith
    obtain ⟨hsc,he'⟩ := robust_scale hq hc hw' hw hb hm hδ hδ' hs
    have hwit := htest H (hGH.trans hed) u g hg
    exact (Real.exp_le_exp.mpr he').trans
      (hwit.field_size hb (by omega) rfl hsc (.inl ⟨π⟩))

end BinaryRamsey
