module
public import Ramsey.Signed.Packing

/-! # Expose a matching after integrating the unpaired rows -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n : ℕ}

def patch (C : Finset (Fin r)) (X Y : Side r n) : Side r n :=
  fun i => if i ∈ C then X i else Y i

theorem avg_patch [NeZero n] (C : Finset (Fin r)) (f : Side r n → ℝ) :
    (𝔼 X, f X) = 𝔼 X, 𝔼 Y, f (patch C X Y) := by
  let e : Side r n × Side r n → Side r n × Side r n :=
    fun p => (patch C p.1 p.2, patch C p.2 p.1)
  have he : Involutive e := by
    rintro ⟨X,Y⟩
    ext i <;> by_cases hi : i ∈ C <;> simp [e,patch,hi]
  have ha := Fintype.expect_equiv he.toPerm (fun p => f (patch C p.1 p.2))
    (fun p => f p.1) (fun _ => rfl)
  simp only [← univ_product_univ,expect_product,Fintype.expect_const] at ha
  exact ha.symm

def inside (C : Finset (Fin r)) (F : Finset (Edge r)) :=
  F.filter fun e => e.1 ∈ C ∧ e.2 ∈ C

def rho (ω : Bits r n) (F : Finset (Edge r)) (i : Fin r)
    (X : Side r n) (x : Fin n) : ℝ :=
  ∏ e ∈ F, if Touch i e then rowSign ω e (update X i x) else 1

theorem abs_rho (ω : Bits r n) (F : Finset (Edge r)) (i : Fin r)
    (X : Side r n) (x : Fin n) : |rho ω F i X x| = 1 := by
  rw [rho,abs_prod]
  apply prod_eq_one
  intro e _
  split <;> simp [rowSign]

theorem single_edge_patch (ω : Bits r n) (X Y : Side r n) (C : Finset (Fin r))
    (e : Edge r) (he : e.1 ∈ C ∨ e.2 ∈ C) :
    rowSign ω e (patch C X Y) =
      (if e.1 ∈ C ∧ e.2 ∈ C then rowSign ω e X else 1) *
      ∏ i, if i ∉ C ∧ Touch i e then rowSign ω e (update X i (Y i)) else 1 := by
  rcases e with ⟨i,j⟩
  simp only at he ⊢
  by_cases hi : i ∈ C
  · by_cases hj : j ∈ C
    · have hh (k : Fin r) : ¬(k ∉ C ∧ Touch k (i,j)) := by
        simp only [Touch]; grind
      simp [hh,hi,hj,rowSign,valPair,patch]
    · have hne : i ≠ j := fun eq => hj (eq ▸ hi)
      rw [prod_eq_single j]
      · simp [Touch,hi,hj,rowSign,valPair,patch,update_of_ne hne]
      · intro k _ hk
        rw [ite_eq_right]
        simp only [Touch]; grind
      · simp
  · have hj := he.resolve_left hi
    have hne : j ≠ i := fun eq => hi (eq ▸ hj)
    rw [prod_eq_single i]
    · simp [Touch,hi,hj,rowSign,valPair,patch,update_of_ne hne]
    · intro k _ hk
      rw [ite_eq_right]
      simp only [Touch]; grind
    · simp

end

section
variable {r n : ℕ} {F M : Finset (Edge r)}

theorem packing_inside (hm : Covering M F) : M ⊆ inside (center M) F := by
  intro e he
  exact mem_filter.mpr ⟨hm.sub he,mem_center.mpr ⟨_,he,Or.inl rfl⟩,
    mem_center.mpr ⟨_,he,Or.inr rfl⟩⟩

theorem signs_patch (ω : Bits r n) (X Y : Side r n) (hm : Covering M F) :
    (∏ e ∈ F, rowSign ω e (patch (center M) X Y)) =
      (∏ e ∈ inside (center M) F, rowSign ω e X) *
      ∏ i, if i ∈ center M then 1 else rho ω F i X (Y i) := by
  let C := center M
  have hl (i : Fin r) :
      (if i ∈ center M then 1 else rho ω F i X (Y i)) =
        ∏ e ∈ F, if i ∉ center M ∧ Touch i e then
            rowSign ω e (update X i (Y i)) else 1 := by
    by_cases hi : i ∈ center M <;> simp [hi,rho]
  simp_rw [hl]
  rw [Finset.prod_comm (s := (univ : Finset (Fin r))) (t := F), inside,
    prod_filter, ← prod_mul_distrib]
  exact prod_congr rfl fun e he => single_edge_patch ω X Y C e (hm.cover e he)

abbrev Unary (r n : ℕ) := Fin r → Fin n → ℝ

def residual (ω : Bits r n) (F M : Finset (Edge r))
    (u : Unary r n) (X : Side r n) : ℝ :=
  (∏ e ∈ inside (center M) F \ M, rowSign ω e X) *
    ∏ i, if i ∈ center M then u i (X i) else 𝔼 x, u i x * rho ω F i X x

def cost (ω : Bits r n) (F : Finset (Edge r)) (u : Unary r n) : ℝ :=
  𝔼 X : Side r n, (∏ e ∈ F, rowSign ω e X) * ∏ i, u i (X i)

theorem contract [NeZero n] (ω : Bits r n) (u : Unary r n) (hm : Covering M F) :
    cost ω F u = 𝔼 X, residual ω F M u X * ∏ e ∈ M, rowSign ω e X := by
  unfold cost
  rw [avg_patch (center M)]
  refine expect_congr rfl fun X _ => ?_
  let g (i : Fin r) (x : Fin n) := if i ∈ center M then u i (X i)
    else u i x * rho ω F i X x
  have he (Y : Side r n) :
      (∏ e ∈ F, rowSign ω e (patch (center M) X Y)) *
          (∏ i, u i (patch (center M) X Y i)) =
        (∏ e ∈ inside (center M) F, rowSign ω e X) * (∏ i, g i (Y i)) := by
    rw [signs_patch ω X Y hm, mul_assoc, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => by
      by_cases hi : i ∈ center M <;> simp [g,hi,patch,mul_comm]
  have hg (i : Fin r) : (𝔼 x, g i x) = if i ∈ center M then u i (X i)
      else 𝔼 x, u i x * rho ω F i X x := by
    by_cases hi : i ∈ center M <;> simp [g,hi]
  simp_rw [he]
  rw [← mul_expect, avg_product g]
  simp_rw [hg]
  unfold residual
  rw [mul_right_comm _ _ (∏ e ∈ M, rowSign ω e X), prod_sdiff (packing_inside hm)]

end


end Ramsey.Signed
