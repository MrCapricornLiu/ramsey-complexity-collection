module
public import Ramsey.Mass.Balance

@[expose] public section

/-! # Select one label per position, avoiding all forbidden pairs -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass.Plan

variable {I V : Type} [Fintype I] [Fintype V] {D : I → I → V → V → Prop}
    {B K δ : ℝ} {A : Table D δ} {S : Finset I} {i : I} {w : I → V → ℝ}
    (P : Plan A K)

def start (i : I) (x : V) := flag (P.live i x)

theorem start_valid (hb : 1 ≤ B) : P.Valid B P.start := by
  constructor
  · intro i y
    unfold start flag
    split <;> constructor <;> linarith
  · intro i y h
    exact by_contra fun hx => h (by simp [start,flag,hx])

theorem start_total : total A P.start = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => expect_eq_zero fun y _ => ?_
  refine max_eq_right (sub_nonpos.mpr (expect_le_expect fun x _ => ?_))
  exact mul_le_of_le_one_left ((A i j).lo x y) (by
    unfold start flag
    split <;> norm_num)

variable [Nonempty V]

theorem start_score (hK : 1 ≤ K) (B : ℝ) :
    P.score B univ P.start ≤ (Fintype.card I:ℝ)*K := by
  rw [score,P.start_total,mul_zero,add_zero]
  refine le_trans (b:=∑ _ : I, K) (sum_le_sum fun j _ => ?_) (by simp)
  have hm : missed (P.start j) = 0 := max_eq_right (sub_nonpos.mpr (P.mass j))
  rw [cost,hm,mul_zero,zero_add]
  refine expect_le univ_nonempty fun y _ => ?_
  have hu := (P.range hK univ j y).2
  unfold start flag
  split <;> simp <;> linarith

theorem select (hB : 0 < B) (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hsym : ∀ i j x y, D i j x y → D j i y x)
    (hw : P.Valid B w)
    (hb : P.score B S w + S.card * error (Fintype.card I) B K δ < B/4) :
    ∃ f : I → V, (∀ j ∈ S, 0 < w j (f j)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬D i j (f i) (f j) := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,he⟩ := P.first S hs
      let T := S.erase i
      let e := error (Fintype.card I) B K δ
      have he' : 0 ≤ e := by
        have := zero_le_one.trans hK
        unfold e error
        positivity
      have hz := P.has_mass (w:=w) hB hK
        (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) he')) hb) hi
      obtain ⟨a⟩ := draw_exists (fun x => (hw.1 i x).1) hz
      obtain ⟨x,hx,hstep⟩ := choose_of_av a (P.av_score hB.le hK hd hw hi he a)
      have hb' : P.score B T (next A B T w i x) + T.card * e < B/4 := by
        have ht : (S.card:ℝ) = T.card + 1 := by exact_mod_cast (card_erase_add_one hi).symm
        rw [ht] at hb
        change P.score B T (next A B T w i x) ≤ P.score B S w + e at hstep
        unfold e at *
        linarith only [hb,hstep]
      obtain ⟨f,hf,hD⟩ := ih T (erase_ssubset hi)
        (P.valid_next hB.le hw T i x) hb'
      have ht (j : I) (hj : j ∈ S) (hne : j ≠ i) : 0 < w j (f j) ∧ ¬D i j x (f j) := by
        have hm : j ∈ T := mem_erase.mpr ⟨hne,hj⟩
        have hh := hf j hm
        rw [next,ite_eq_left hm] at hh
        exact step_pos _ hh
      refine ⟨Function.update f i x,?_,?_⟩
      · intro j hj
        by_cases hne : j = i
        · subst j
          simpa using hx
        · rw [Function.update_of_ne hne]
          exact (ht j hj hne).1
      intro j hj l hl hne
      by_cases hji : j = i
      · subst j
        rw [Function.update_self,Function.update_of_ne hne.symm]
        exact (ht _ hl hne.symm).2
      rw [Function.update_of_ne hji]
      by_cases hli : l = i
      · subst l
        rw [Function.update_self]
        exact fun h => (ht _ hj hji).2 (hsym _ _ _ _ h)
      rw [Function.update_of_ne hli]
      exact hD j (mem_erase.mpr ⟨hji,hj⟩) l (mem_erase.mpr ⟨hli,hl⟩) hne
    · exact ⟨fun _ => Classical.arbitrary _,by simp [not_nonempty_iff_eq_empty.mp hs],
        by simp [not_nonempty_iff_eq_empty.mp hs]⟩

theorem assignment (hB : 1 ≤ B) (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hsym : ∀ i j x y, D i j x y → D j i y x)
    (hb : (Fintype.card I:ℝ)*K + Fintype.card I * error (Fintype.card I) B K δ < B/4)
    (P : Plan A K) : ∃ f : I → V, ∀ i j, i ≠ j → ¬D i j (f i) (f j) := by
  obtain ⟨f,_,hf⟩ := P.select (zero_lt_one.trans_le hB) hK hd hsym (P.start_valid hB)
    (S:=univ) (by rw [card_univ]; exact lt_of_le_of_lt (add_le_add_left (P.start_score hK B) _) hb)
  exact ⟨f,fun i j => hf i (mem_univ _) j (mem_univ _)⟩

end Ramsey.Mass.Plan
