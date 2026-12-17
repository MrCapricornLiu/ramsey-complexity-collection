module
public import Ramsey.Unary.Pairs
public import Ramsey.Unary.Ordered

/-! # A clique hitting inequality based on pair collisions -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary.Pairs

variable {V : Type} {Q C : Finset (Finset V)} {q k h : ℕ}

theorem Meets.bound (hit : Meets Q C q) :
    (Q.card:ℝ)^2 ≤ C.card * collision Q q := by
  by_cases he : Q = ∅
  · simp [he,collision]
  choose! f hf hw hsub using hit
  let z (u : Finset V) (A : Finset V) := flag (f A = u)
  have ht (A : Finset V) (ha : A ∈ Q) : ∑ u ∈ C, z u A = 1 := by
    rw [sum_eq_single_of_mem (f A) (hf A ha) (fun b _ h => by simp [z,flag,h.symm])]
    simp [z,flag]
  have hj (A : Finset V) (ha : A ∈ Q) (B : Finset V) (hb : B ∈ Q) :
      ∑ u ∈ C, z u A * z u B ≤ flag (q ≤ (A ∩ B).card) := by
    rw [sum_eq_single_of_mem (f A) (hf A ha) (fun b _ h => by simp [z,flag,h.symm])]
    by_cases hh : f B = f A
    · have hs : f A ⊆ A ∩ B :=
        subset_inter (hsub A ha) (hh ▸ hsub B hb)
      have hl := (hw A ha).symm.le.trans (card_le_card hs)
      simp [z,flag,hh,hl]
    · simp [z,flag,hh]
      split <;> norm_num
  have hc : ∑ u ∈ C, (∑ A ∈ Q, z u A)^2 ≤ collision Q q := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun A ha => ?_
    rw [sum_comm]
    refine sum_le_sum fun B hb => ?_
    simpa only [mul_comm] using hj A ha B hb
  have hh := sum_mul_sq_le_sq_mul_sq C (fun _ => (1:ℝ)) (fun u => ∑ A ∈ Q, z u A)
  simp only [one_mul, one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  have hz : ∑ u ∈ C, ∑ A ∈ Q, z u A = (Q.card:ℝ) := by
    rw [sum_comm,sum_congr rfl ht]
    simp
  rw [hz] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hc (by positivity))

section
variable [Fintype V] {F : Type} [Field F] {R : V → V → Prop}

private lemma restrict {p : MvPolynomial (Fin k × V) F}
    (hp : Proves R (fun _ _ => True) q C p) (A : Fin k → V → Prop) :
    Proves R A q C p := by
  induction hp with
  | input h =>
    cases h with
    | row i => exact .input (.row i)
    | boolean z => exact .input (.boolean z)
    | forbidden h h' => exact .input (.forbidden h h')
    | single i h => exact .input (.single i h)
    | outside h => exact (h trivial).elim
  | linear a b _ _ h g => exact .linear a b h g
  | times z _ pay ih =>
    refine .times z ih ?_
    rintro e he ⟨x,hx,hz⟩ hq
    exact pay _ he ⟨x,⟨fun _ _ => trivial,hx.2⟩,hz⟩ hq

theorem meets [Nonempty V] (sym : ∀ x y, R x y → R y x) (hq : 2 ≤ q)
    (hh : 2*q-1 ≤ h)
    (hp : Proves R (fun (_ : Fin k) _ => True) q C (1 : MvPolynomial (Fin k × V) F)) :
    Meets (cliques R h) C q := by
  intro H hH
  obtain ⟨hm,hc⟩ := mem_filter.mp hH
  have hs := (mem_powersetCard.mp hm).2
  let A : Fin k → V → Prop := fun _ v => v ∈ H
  let Z := (univ : Finset V) \ H
  have hz (i) (v) (h : A i v) : v ∉ Z := fun hv => (mem_sdiff.mp hv).2 h
  have hsym : ∀ x y, fill R Z x y → fill R Z y x := by
    rintro x y ⟨hne,hx|hy|hr⟩
    · exact ⟨hne.symm,.inr (.inl hx)⟩
    · exact ⟨hne.symm,.inl hy⟩
    · exact ⟨hne.symm,.inr (.inr (sym _ _ hr))⟩
  have he : Extend (fill R Z) (filterRows A (· ∈ H)) (2*q-2) := by
    intro i W hW
    obtain ⟨v,hv,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show W.card < H.card by omega)
    refine ⟨v,⟨hv,hv⟩,fun u hu => ?_⟩
    have hne : v ≠ u := fun e => hn (e ▸ hu)
    by_cases h : u ∈ H
    · exact ⟨hne,.inr (.inr (hc v hv u h hne))⟩
    · exact ⟨hne,.inr (.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩))⟩
  obtain ⟨W,hw,hwq,hwH⟩ := hitting _ _ _ _ _ _ _ _ hsym (fun _ hv => hv.1 rfl)
    hq he ((restrict hp A).fill_outside Z hz hq)
  exact ⟨W,hw,hwq,fun _ hv => hwH _ hv⟩

theorem hard_collision [Nonempty V] {s : ℝ} (sym : ∀ x y, R x y → R y x)
    (hq : 2 ≤ q) (hh : 2*q-1 ≤ h) (hz : 0 < (cliques R h).card)
    (hb : s * collision (cliques R h) q ≤ ((cliques R h).card:ℝ)^2) :
    Hard R (fun (_ : Fin k) _ => True) q s := by
  have ht : 0 < collision (cliques R h) q := by
    obtain ⟨A,ha⟩ := card_pos.mp hz
    have hs := (mem_powersetCard.mp (mem_filter.mp ha).1).2
    have hn (E : Prop) : 0 ≤ flag E := by unfold flag; split <;> norm_num
    refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => hn _) ⟨A,ha,?_⟩
    exact sum_pos' (fun _ _ => hn _) ⟨A,ha,by simp [flag,hs,show q ≤ h by omega]⟩
  intro F _ C hp
  exact le_of_mul_le_mul_right (hb.trans (meets sym hq hh hp).bound) ht

end

theorem covers : CliqueGoal := by
  intro V _ _ _ R k q h sym _ hq hh F _ n f
  have hhit := meets sym hq hh (f.proves _ hq (by simp))
  exact ⟨hhit,hhit.bound⟩

end Ramsey.Unary.Pairs
