module
public import Ramsey.Prune.Tree

/-! # Counting all masked low-degree phases under arbitrary position encodings -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open BinaryRamsey
open Parity (K V)
open Signed (Side)

variable {m n d p t : ℕ}

abbrev Label (m n : ℕ) := Position m → Fin n → Vert m
abbrev Mask (m n : ℕ) := Position m → Fin n → Bool

def encode (a : Label m n) (X : Side (3*m) n) : Assignment m :=
  fun z => Option.elim z true (fun q => a q.1 (X q.1) q.2)

def accept (b : Mask m n) (X : Side (3*m) n) : Prop := ∀ i, b i (X i) = true

abbrev Seed (m n d : ℕ) := V (Variable m) d × Label m n × Mask m n

def test (s : Seed m n d) (X : Side (3*m) n) : ℝ :=
  ch (s.1.val (encode s.2.1 X)) * Guards.mark (accept s.2.2 X)

def family (m n d : ℕ) : Finset (Side (3*m) n → ℝ) :=
  univ.image (test (m:=m) (n:=n) (d:=d))

theorem bounded (f : Side (3*m) n → ℝ) (hf : f ∈ family m n d) (X) : |f X| ≤ 1 := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp hf
  rw [test,abs_mul,abs_ch,one_mul,Guards.mark]
  split <;> norm_num

theorem constant (m n d : ℕ) : 1 ∈ family m n d := by
  let s : Seed m n d := (0,fun _ _ _ => false,fun _ _ => true)
  refine mem_image.mpr ⟨s,mem_univ _,?_⟩
  funext X
  simp [test,s,accept,ch,Guards.mark]

theorem vars (m : ℕ) : Fintype.card (Variable m) = 3*m*m+1 := by
  simp [Variable,Position]

theorem dimension (m d : ℕ) : Module.finrank K (V (Variable m) d) ≤ monomials m d := by
  let A := (univ : Finset (Variable m)).powerset.filter fun s => s.card ≤ d
  have h : V (Variable m) d = Submodule.span K ↑(A.image (bitMon K)) := by
    unfold V rm
    congr 1
    ext g
    simp [A,eq_comm]
  rw [h]
  refine ((finrank_span_finset_le_card (R:=K) _).trans card_image_le).trans_eq ?_
  have hc := sum_card_fiberwise_eq_card_filter (univ : Finset (Variable m)).powerset
    (range (d+1)) Finset.card
  simp only [mem_range,Nat.lt_succ_iff,← powersetCard_eq_filter,card_powersetCard,
    card_univ,vars] at hc
  exact hc.symm

theorem count_seed (m n d : ℕ) : Fintype.card (Seed m n d) ≤
    2^(monomials m d + (3*m)*n*(m+1)) := by
  unfold Seed
  rw [Fintype.card_prod,Fintype.card_prod,Module.card_eq_pow_finrank (K:=K),
    show Fintype.card K = 2 from ZMod.card 2]
  have hv : Fintype.card (Vert m) = 2^m := by simp [Vert]
  simp only [Label,Mask,Fintype.card_fun,hv,Fintype.card_fin,Position,Fintype.card_bool]
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine Nat.add_le_add (dimension _ _) ?_
  exact le_of_eq (by ring)

theorem count (h : Enough m d n t p) : (family m n d).card ≤ 2^p := by
  refine card_image_le.trans ?_
  rw [card_univ]
  exact (count_seed m n d).trans (Nat.pow_le_pow_right (by decide) h.count)

end Ramsey.Prune
