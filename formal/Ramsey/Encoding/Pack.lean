module
public import Ramsey.Encoding.PackSlots

@[expose] public section

/-! # Two batches compatible with a single permutation

Use integer lines to share slots across tests. The first coordinate of
each point is its position, so every occurrence of a slot uses exactly
the encoding for which it was allocated. Two shared positions determine
the line and hence the test.
-/

noncomputable section
open scoped Classical
open Function
namespace Ramsey.Encoding

private theorem slope_eq {i j a b c d : ℕ} (hij : i < j)
    (hi : a + i * b = c + i * d) (hj : a + j * b = c + j * d) : b = d := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hij)
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

/-- A collision of inspected graph entries identifies both the batch
and the test, even though two tests can share a whole vertex subcube. -/
theorem compatible_packing {m a b B : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (L : Names m)
    (hc : (3*m)*((3*m)*(2*B)) * (1+2^b) ≤ 2^a) :
    ∃ (v : Equiv.Perm (Vert m)) (P : Bool → Batch m a B),
      (∀ u r, Injective (P u r)) ∧ (∀ u r, Compatible L v e (P u r)) ∧
      ∀ u v r s x y, inspected e (P u r) x y → inspected e (P v s) x y →
        u = v ∧ r = s := by
  let S := Positions m × Fin ((3*m)*(2*B))
  have hcard : Fintype.card S * (1+2^b) ≤ 2^a := by
    simpa [S,Positions] using hc
  obtain ⟨v,p,hp,hv⟩ := compatible_slots e (fun t : S => L t.1) hcard
  let point (r : Fin (2*B) × Fin (2*B)) (i : Positions m) : S :=
    (i, ⟨r.1.val + i.val * r.2.val, by
      calc
        _ < 2*B + i.val * (2*B) :=
          add_lt_add_of_lt_of_le r.1.isLt (Nat.mul_le_mul_left _ r.2.isLt.le)
        _ = (i.val + 1) * (2*B) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ 3*m * (2*B) := Nat.mul_le_mul_right _ i.isLt⟩)
  let q (r i) := p (point r i)
  have hinj (r) : Injective (q r) := fun _ _ h => congrArg Prod.fst (hp h)
  have hcomp (r) : Compatible L v e (q r) := fun i z => hv (point r i) z
  have hcross (r s) (i j u w : Positions m) (hij : i ≠ j)
      (h₁ : q r i = q s u) (h₂ : q r j = q s w) : r = s := by
    have hi := hp h₁
    have hj := hp h₂
    have hiu : i = u := congrArg Prod.fst hi
    have hjw : j = w := congrArg Prod.fst hj
    subst u w
    have hi' : r.1.val + i.val * r.2.val = s.1.val + i.val * s.2.val :=
      congrArg (fun z => z.2.val) hi
    have hj' : r.1.val + j.val * r.2.val = s.1.val + j.val * s.2.val :=
      congrArg (fun z => z.2.val) hj
    have hs : r.2.val = s.2.val := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact slope_eq h hi' hj'
      · exact slope_eq h hj' hi'
    rw [hs] at hi'
    exact Prod.ext (Fin.ext (Nat.add_right_cancel hi')) (Fin.ext hs)
  have hsize : Fintype.card (Bool × (Fin B × Fin B)) ≤ Fintype.card (Fin (2*B) × Fin (2*B)) := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    nlinarith
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le hsize
  refine ⟨v,fun u r => q (f (u,r)),fun _ _ => hinj _,fun _ _ => hcomp _,?_⟩
  rintro u w r s x y ⟨i,j,hij,x₁,x₂,h₁,h₂⟩ ⟨i',j',_,y₁,y₂,h₃,h₄⟩
  have hf : f (u,r) = f (w,s) := by
    apply hcross _ _ i j i' j' hij
    · simpa only [pref_embed] using congrArg (pref e) (h₁.trans h₃.symm)
    · simpa only [pref_embed] using congrArg (pref e) (h₂.trans h₄.symm)
  exact Prod.mk.inj (f.injective hf)

end Ramsey.Encoding
