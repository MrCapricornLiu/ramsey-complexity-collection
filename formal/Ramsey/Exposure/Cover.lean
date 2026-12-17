module
public import Ramsey.Exposure.Rules
public import Ramsey.Exposure.Trigger

/-! # Extracting a certifiable next witness from overexposure -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n : ℕ} {b : ℝ} {S X J Y e Q : Site n} {x : Labels (Fin n) t r}

theorem old_part (p : Setup t r n b) (h : witness b Q x) (hs : J ∪ Y ⊆ Q)
    (hd : Disjoint J Y) (he : e ⊆ Y) (hc : e.card = 2) (hg : 8*(t:ℝ)*g x e ≤ b)
    (hu : 8*((g x (J ∪ Y):ℝ)-g x J) ≤ (r:ℝ)*Y.card) :
    L (J ∪ Y) x ≤ old n (J ∪ Y).card b := by
  have hy : 2 ≤ Y.card := hc.ge.trans (card_le_card he)
  have hj := h.2.2.2 J (subset_union_left.trans hs)
  have ht := card_union_of_disjoint hd
  have hk : short t (J.card+Y.card) := by
    rw [← ht]
    exact (show ((J ∪ Y).card:ℝ) ≤ Q.card by exact_mod_cast card_le_card hs).trans h.2.1
  have ha := extend_bound p.ht hd ht.le x
  rw [ht]
  apply ha.trans
  apply (mul_le_mul_of_nonneg_left hj (nn _)).trans
  apply spend p hy hk hu
  intro hz hn
  have h₁ : J = ∅ := card_eq_zero.mp hz
  have h₂ : Y = e := (eq_of_subset_of_card_le he (by omega)).symm
  rw [h₁,h₂,empty_union,g_empty,Nat.cast_zero,sub_zero]
  exact hg

/-- A stronger bad event ignoring even the survival condition. -/
def bad (b : ℝ) (S : Site n) (x : Labels (Fin n) t r) : Prop :=
  regular x S ∧ (t:ℝ)^2/4 < ((pairs S ∩ reveal b x).card:ℝ)

theorem cover (p : Setup t r n b) (hs : S.card = t) (hx : X.card ≤ t/512)
    (hb : bad b S x) :
    ∃ Q : Site n, 2 ≤ (Q ∩ (X ∪ S)).card ∧ Q.card ≤ t ∧ step b (X ∪ S) Q x := by
  obtain ⟨A,ha,_,hn,hg⟩ := nucleus p hb.1 hx
  obtain ⟨e,he,hd,he'⟩ := trigger p hs hb.1 hn (reveal b x) hb.2
  obtain ⟨hes,hc⟩ := mem_powersetCard.mp (mem_inter.mp he).1
  obtain ⟨Q,heq,hq⟩ := (mem_filter.mp (mem_inter.mp he).2).2
  let R := Q ∩ (X ∪ S)
  let J := R ∩ A
  let Y := R \ A
  have hr : e ⊆ R := subset_inter heq (hes.trans subset_union_right)
  have ey : e ⊆ Y := by
    intro i hi
    exact mem_sdiff.mpr ⟨hr hi,fun h => disjoint_left.mp hd h hi⟩
  have hy : Y ⊆ S := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (mem_inter.mp h₁).2).resolve_left (fun e => h₂ (ha e))
  have eq : J ∪ Y = R := by
    change R ∩ A ∪ R \ A = R
    rw [union_comm,sdiff_union_inter]
  have hj : J ⊆ A := inter_subset_right
  have hv : Disjoint A Y := disjoint_sdiff
  have hu := hg J hj Y hy hv
  have hsub : J ∪ Y ⊆ Q := eq ▸ (show R ⊆ Q from inter_subset_left)
  have v := old_part p hq hsub (hv.mono_left hj) ey hc he' hu
  rw [eq] at v
  exact ⟨Q,hc.ge.trans (card_le_card hr),p.short_card hq.2.1,v,hq.2.2.1⟩

end Ramsey.Exposure
