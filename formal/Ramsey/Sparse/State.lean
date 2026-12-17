module
public import Ramsey.Sparse.Model

@[expose] public section

/-! # Restricting a common subcube dictionary

When a literal is already fixed modulo the low-degree consequences, the
corresponding assignment costs nothing. Otherwise multiply by the opposite
literal and count one unit of degree. -/

noncomputable section
open scoped Classical BigOperators
open Finset MvPolynomial
namespace Ramsey.Sparse

variable {σ F : Type} [Field F] {D t b : ℕ} {J : Submodule F (Func σ F)}
  {M f g : Func σ F} {S : Finset σ} {x : Point σ}

theorem one_low : (1 : Func σ F) ∈ Low σ F t :=
  ⟨1,by simp,by ext; simp [booleanEval]⟩

theorem low_mono (h : t ≤ b) : Low σ F t ≤ Low σ F b := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.trans h,rfl⟩

theorem low_mul (hf : f ∈ Low σ F t) (hg : g ∈ Low σ F b) : f*g ∈ Low σ F (t+b) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),
    by ext; simp [booleanEval]⟩

theorem bit_low (z : σ) : bit F z ∈ Low σ F 1 :=
  ⟨X z,by simp,by ext; simp [booleanEval,bit]⟩

theorem lit_low (l : σ × Bool) : lit F l ∈ Low σ F 1 := by
  unfold lit
  split
  · exact bit_low _
  · exact Submodule.sub_mem _ one_low (bit_low _)

private theorem offset_low (z : σ) (c : Bool) : bit F z - value F c ∈ Low σ F 1 := by
  apply Submodule.sub_mem _ (bit_low z)
  cases c
  · exact Submodule.zero_mem _
  · exact one_low

theorem cell_low (T : Term σ) : cell F T ∈ Low σ F T.card := by
  induction T using Finset.induction_on with
  | empty => simpa [cell] using (one_low (σ:=σ) (F:=F) (t:=0))
  | insert z T hz ih =>
    simpa [cell,prod_insert hz,card_insert_of_notMem hz,Nat.add_comm] using
      low_mul (lit_low (F:=F) z) ih

private theorem lit_eval (l : σ × Bool) (a : Point σ) :
    lit F l a = if a l.1 = l.2 then 1 else 0 := by
  cases h : l.2 <;> cases e : a l.1 <;> simp [lit,bit,e,h]

private theorem pin_live {T : Term σ} (h : alive S x T) :
    pin S x (cell F T) = cell F (free S T) := by
  funext y
  unfold pin cell free
  rw [prod_apply,prod_apply,prod_filter]
  refine prod_congr rfl fun l hl => ?_
  rw [lit_eval,lit_eval]
  by_cases hv : l.1 ∈ S
  · simp [hv,h l hl hv]
  simp [hv]

private theorem pin_dead {T : Term σ} (h : ¬ alive S x T) :
    pin S x (cell F T) = 0 := by
  unfold alive at h
  push Not at h
  obtain ⟨l,hl,hv,hx⟩ := h
  funext y
  unfold pin cell
  rw [prod_apply]
  exact prod_eq_zero hl (by simp [lit_eval,hv,hx])

theorem pin_space {Γ : Finset (Term σ)}
    (h : ∀ T ∈ Γ, alive S x T → (free S T).card ≤ b)
    (hf : f ∈ space F Γ) : pin S x f ∈ Low σ F b := by
  refine Submodule.span_induction (p:=fun u _ => pin S x u ∈ Low σ F b) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨T,hT,rfl⟩
    by_cases ha : alive S x T
    · rw [pin_live ha]
      exact low_mono (h T hT ha) (cell_low _)
    · rw [pin_dead ha]
      exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂
  · exact fun c _ _ h₁ => Submodule.smul_mem _ c h₁

theorem start (h1 : (1 : Func σ F) ∉ J) : State J ∅ (fun _ => false) 0 :=
  ⟨1,one_low,h1,by simp⟩

theorem advance (hJ : Stable J D) (h : State J S x t) (ht : t+2 ≤ D)
    (z : σ) (_ : z ∉ S) (c : Bool) :
    State J (insert z S) (Function.update x z c) t ∨
    State J (insert z S) (Function.update x z (!c)) (t+1) := by
  obtain ⟨M,hm,hn,he⟩ := h
  let q := bit F z - value F c
  by_cases hq : M * q ∈ J
  · left
    refine ⟨M,hm,hn,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [Function.update_self]
      exact hq
    rw [Function.update_of_ne (show i ≠ z by rintro rfl; contradiction)]
    exact he i hi
  right
  have hlow : q ∈ Low σ F 1 := offset_low _ _
  refine ⟨M*q,low_mul hm hlow,hq,?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · rw [Function.update_self,mul_assoc]
    have hzero : q * (bit F i - value F (!c)) = 0 := by
      funext y
      cases c <;> cases hv : y i <;> simp [q,value,bit,hv]
    rw [hzero,mul_zero]
    exact Submodule.zero_mem _
  rw [Function.update_of_ne (show i ≠ z by rintro rfl; contradiction),mul_right_comm]
  exact hJ (low_mul hm (offset_low _ _)) hlow (he i hi) ht

end Ramsey.Sparse
