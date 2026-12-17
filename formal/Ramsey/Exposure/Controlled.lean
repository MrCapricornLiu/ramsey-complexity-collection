module
public import Ramsey.Exposure.History

/-! # Verification of the simultaneous local certificates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n : ℕ} {b D : ℝ}

theorem regular_pin (S : Site n) (x y : Labels (Fin n) t r) (h : regular x S) :
    regular (pin S x y) S := by
  have hu (l : Fin r) :
      row (pin S x y) l '' (S : Set (Fin n)) = row x l '' (S : Set (Fin n)) := by
    apply Set.image_congr
    intro i hi
    rw [row,row,pinned (show i ∈ S from hi)]
  have hw (l : Fin r) :
      col (pin S x y) l '' (S : Set (Fin n)) = col x l '' (S : Set (Fin n)) := by
    apply Set.image_congr
    intro i hi
    rw [col,col,pinned (show i ∈ S from hi)]
  apply le_trans _ h
  apply sum_le_sum
  intro l _
  unfold nullity
  rw [hu l,hw l]

theorem controlled (p : Setup t r n b) (hb : RankBounds t D)
    (hD : D*r*(bits t)^2 ≤ b/4) : Controlled (shield t r n b) b := by
  constructor
  · exact deletion p hb hD
  · intro S x hs hr
    apply le_trans _ (history_bound p hs x)
    apply expect_le_expect
    intro y _
    apply mark_mono
    exact fun h => ⟨regular_pin S x y hr,h.2⟩
  · intro J x hk hd e he hn
    have h := (L_empty hb p.layers x).trans (mono hD)
    exact available h hk hd he hn
  · intro J x y he hx
    change L J y ≤ second t r n J.card b
    rw [← L_congr he]
    exact hx
  intro S J x hs hj _ _ hx
  exact (transfer p.ht hs hj x).trans hx

theorem setup (hD : 0 < D) (ht : 2^horizon ≤ t) (hr : 2 ≤ r) (hn : t ≤ n)
    (hc : two (49/100*(r:ℝ)*t) ≤ (n:ℝ)) (hb : 65536*(D+1)*r*(bits t)^2 ≤ b) :
    Setup t r n b ∧ D*r*(bits t)^2 ≤ b/4 := by
  have hh : 0 ≤ D*r*(bits t)^2 := by positivity
  have he : 0 ≤ (r:ℝ)*(bits t)^2 := by positivity
  exact ⟨⟨ht,hr,hn,hc,by linarith only [hh,hb]⟩,by linarith only [hh,hb,he]⟩

end Ramsey.Exposure
