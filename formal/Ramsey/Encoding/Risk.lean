module
public import Ramsey.Encoding.Count

@[expose] public section

/-! # Two independent batches for each tuple of encodings -/

noncomputable section
open scoped BigOperators Classical
open Function BinaryRamsey
namespace Ramsey.Encoding

set_option synthInstance.maxSize 1024

variable {a b m B : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (L : Names m)

def Packed (B : ℕ) : Prop :=
  ∃ (v : Equiv.Perm (Vert m)) (p : Bool → Batch m a B), (∀ u r, Injective (p u r)) ∧
    (∀ u r, Compatible L v e (p u r)) ∧
    ∀ u w r s x y, inspected e (p u r) x y → inspected e (p w s) x y → u = w ∧ r = s

theorem fail (hb : 512 ≤ b) (hk : 3*m ≤ b^2) (hc : Packed e L B) :
    (𝔼 g : RG m, flag (¬Pass L e g)) ≤ (1 + (exCount m b : ℝ)) *
      Real.exp (-(2:ℝ)^(b/8)) ^ (B*B) := by
  obtain ⟨v,p,hp,ha,hdis⟩ := hc
  have hδ : ∀ u i, (𝔼 g : RG m, flag (Miss e (p u) i g)) ≤
      Real.exp (-(2:ℝ)^(b/8)) ^ (B*B) := fun u =>
    miss_bound e (p u) (hp u) (fun _ _ _ _ h h' => (hdis _ _ _ _ _ _ h h').2) hb hk
  have hq : ∀ i g h, (∀ x y, ¬footprint e (p false) x y → g x y = h x y) →
      (Miss e (p true) i g ↔ Miss e (p true) i h) := by
    intro i g h he
    apply miss_local
    rintro x y ⟨r,hr⟩
    apply he
    rintro ⟨s,hs⟩
    exact Bool.false_ne_true (hdis _ _ _ _ _ _ hs hr).1
  have h := two_tests _ _ _ (by positivity) (miss_local e (p false)) hq
    (hδ _ 0) (hδ _) (miss_count e (p false))
  rw [← expect_restrictGraph v v.injective] at h
  refine le_trans (Finset.expect_le_expect fun g _ => flag_mono ?_) h
  intro hbad
  by_contra hnone
  apply hbad
  intro F _
  have he : ∃ u r, Tested F e (p u r) (fun x y => g (v x) (v y)) := by
    by_contra! hn
    exact hnone ⟨ringChar F,⟨F,inferInstance,rfl,hn false⟩,⟨F,inferInstance,rfl,hn true⟩⟩
  obtain ⟨u,r,ht⟩ := he
  exact ⟨v,p u r,hp u r,ha u r,ht⟩

def Tests (G : SimpleGraph (Vert m)) : Prop :=
  ∀ g : RG m, simple g = G → Pass L e g

theorem tests_simple (g : RG m) : Tests e L (simple g) ↔ Pass L e g := by
  refine ⟨fun h => h g rfl,?_⟩
  intro h g' he F _
  obtain ⟨v,p,hp,ha,ht⟩ := h F
  refine ⟨v,p,hp,ha,?_⟩
  exact (tested_congr (congrArg (reindex v) he) F p).mpr ht

def AllTests (G : SimpleGraph (Vert m)) : Prop :=
  ∀ H, Edit (Parity.editLimit m b) G H → ∀ L, Tests e L H

theorem all_fail (hb : 512 ≤ b) (hm : 8*b ≤ m) (hk : 3*m ≤ b^2)
    (hc : ∀ L, Packed e L (pool m b)) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬AllTests e G)) ≤ (1/2:ℝ)^m := by
  apply le_trans _ (union_bound hb hm hk)
  refine flag_union_bound _ (fun t : Names m × EditCode m b =>
    fun G => ¬Tests e t.1 (editPerm t.2 G)) ?_ ?_
  · intro G h
    unfold AllTests at h
    push Not at h
    obtain ⟨H,he,L,hn⟩ := h
    obtain ⟨p,rfl⟩ := edit_cover he
    exact ⟨(L,p),hn⟩
  rintro ⟨L,p⟩
  rw [Fintype.expect_equiv (editPerm p) _ (fun G => flag (¬Tests e L G)) (fun _ => rfl)]
  rw [← expect_simple]
  simp_rw [tests_simple]
  refine (fail e L hb hk (hc L)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
    (exp_half _) _) (by positivity)

end Ramsey.Encoding
