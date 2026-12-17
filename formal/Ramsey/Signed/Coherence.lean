module
public import Ramsey.Signed.High
public import Ramsey.Signed.Contract

/-! # Coherence of mixed words uniformly over the opposing choices -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n : ℕ}

def rowWord (ω : Bits r n) (i : Fin r) (F : Finset (Edge r)) (B : Finset (Fin r))
    (X Y : Side r n) (x : Fin n) : ℝ :=
  rho ω F i X x * ∏ j ∈ B, cross ω i j x (Y j)

theorem abs_rowWord (ω : Bits r n) (i : Fin r) (F : Finset (Edge r)) (B : Finset (Fin r))
    (X Y : Side r n) (x : Fin n) : |rowWord ω i F B X Y x| = 1 := by
  simp [rowWord,abs_mul,abs_rho,abs_prod,cross]

theorem rho_no_cross (ω : Bits r n) (i j : Fin r) (F : Finset (Edge r))
    (X : Side r n) (x u v : Fin n) :
    rho (bitFlip (crossKey i j u v) ω) F i X x = rho ω F i X x := by
  unfold rho
  refine prod_congr rfl fun e _ => ?_
  simp only [rowSign, flip_ne _ _ (xkey_ne_cross _ _ _ _ _ _)]

theorem row_flip_other (ω : Bits r n) (i j : Fin r) (F : Finset (Edge r))
    (B : Finset (Fin r)) (X Y : Side r n) (x u v : Fin n)
    (hne : x ≠ u ∨ Y j ≠ v) :
    rowWord (bitFlip (crossKey i j u v) ω) i F B X Y x = rowWord ω i F B X Y x := by
  unfold rowWord
  rw [rho_no_cross]
  congr 1
  apply spin_away
  intro k _
  rw [Ne, crossKey_eq]
  grind

theorem row_flip_same (ω : Bits r n) (i j : Fin r) (F : Finset (Edge r))
    (B : Finset (Fin r)) (X Y : Side r n) (x : Fin n) (hj : j ∈ B) :
    rowWord (bitFlip (crossKey i j x (Y j)) ω) i F B X Y x =
      -rowWord ω i F B X Y x := by
  unfold rowWord
  rw [rho_no_cross, ← mul_neg]
  congr 1
  exact spin_once _ (fun k => crossKey i k x (Y k)) _ _ hj rfl
    (fun k _ h => by simp [h])

theorem row_toggle (i : Fin r) (F : Finset (Edge r)) (B : Finset (Fin r))
    (X X' Y Y' : Side r n) (hd : ∃ j ∈ B, Y j ≠ Y' j) :
    Toggles fun ω x => rowWord ω i F B X Y x * rowWord ω i F B X' Y' x := by
  obtain ⟨j,hj,hn⟩ := hd
  refine ⟨fun _ _ => by simp only [abs_mul,abs_rowWord,one_mul],
    fun x => ⟨bitFlip (crossKey i j x (Y j)),?_,?_⟩⟩
  · intro ω
    simp only [row_flip_same _ _ _ _ _ _ _ _ hj,
      row_flip_other _ _ _ _ _ _ _ _ _ _ (Or.inr hn.symm),neg_mul]
  · intro ω u hu
    simp only [row_flip_other _ _ _ _ _ _ _ _ _ _ (Or.inl hu)]

def Coherent (ω : Bits r n) (κ : ℕ) : Prop :=
  ∀ i F B X X' Y Y', (∃ j ∈ B, Y j ≠ Y' j) →
    |𝔼 x, rowWord ω i F B X Y x * rowWord ω i F B X' Y' x| ≤ tiny κ 512

end

section
abbrev Cue (r n : ℕ) := (Fin r × Finset (Edge r) × Finset (Fin r)) ×
    (Side r n × Side r n) × (Side r n × Side r n)

variable {r n κ : ℕ}

theorem cue_size (s : Scale r n κ) :
    (Fintype.card (Cue r n) : ℝ) ≤ (κ:ℝ)^(40000*r) := by
  simp only [Cue,Edge,Side,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_finset,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_mul _ r r]
  have ha : ((2:ℝ)^r)^r ≤ (κ:ℝ)^r := pow_le_pow_left₀ (by positivity) s.twor _
  have hb : (n:ℝ)^r ≤ ((κ:ℝ)^8192)^r := pow_le_pow_left₀ (by positivity) s.nhi _
  calc
    _ ≤ ((κ:ℝ) * ((κ:ℝ)^r * κ)) *
        ((((κ:ℝ)^8192)^r * ((κ:ℝ)^8192)^r) *
          (((κ:ℝ)^8192)^r * ((κ:ℝ)^8192)^r)) := by
      gcongr
      · exact s.r_le
      · exact s.twor
    _ = (κ:ℝ)^(32769*r+2) := by
      simp only [← pow_mul]
      ring
    _ ≤ _ := pow_le_pow_right₀ s.k1 (by have := s.rows; omega)

theorem coherent_prob [NeZero n] (s : Scale r n κ) :
    (𝔼 ω : Bits r n, mark (¬ Coherent ω κ)) ≤ tiny κ 16 := by
  let f (c : Cue r n) (ω : Bits r n) (x : Fin n) :=
    rowWord ω c.1.1 c.1.2.1 c.1.2.2 c.2.1.1 c.2.2.1 x *
      rowWord ω c.1.1 c.1.2.1 c.1.2.2 c.2.1.2 c.2.2.2 x
  let H (c : Cue r n) := ∃ j ∈ c.1.2.2, c.2.2.1 j ≠ c.2.2.2 j
  have ht (c : Cue r n) (hc : H c) : Toggles (f c) :=
    row_toggle _ _ _ _ _ _ _ hc
  refine le_trans ?_ (union_toggles s f H ht (cue_size s))
  refine expect_le_expect fun ω _ => mark_mono fun hn hp => hn ?_
  intro i F B X X' Y Y' hd
  exact hp ((i,F,B),(X,X'),(Y,Y')) hd

end


end Ramsey.Signed
