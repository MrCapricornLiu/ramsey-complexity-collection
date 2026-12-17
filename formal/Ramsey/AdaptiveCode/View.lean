module
public import Ramsey.AdaptiveCode.Scale
public import Ramsey.AdaptiveCode.Transfer
public import Ramsey.AdaptiveCode.Uniform
public import Ramsey.Unary.Ordered

/-! # The same high-probability event for editing, ordering and recoding -/
@[expose] public section
noncomputable section
open Finset Filter
namespace Ramsey.AdaptiveCode

variable {V : Type} [Fintype V] {m k r : ℕ} {R H : V → V → Prop} {ε : ℝ}

private lemma first_moment (hm : 2 ≤ m) :
    ((2^m:ℕ):ℝ)^(3*m) * (1/2:ℝ)^((3*m).choose 2) ≤ 1/((2^m:ℕ):ℝ) := by
  have he : m*(3*m)+m ≤ (3*m).choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide)]
    have hn : 3*m-1+1 = 3*m := by omega
    nlinarith [congrArg (fun n => 3*m*n) hn]
  push_cast
  rw [div_pow,one_pow,← pow_mul,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) he

private lemma ordered [LinearOrder V] (h : ScaleOK ε m r) (hn : Fintype.card V = 2^m)
    (hu : Uniform R (3*m) r) (he : Edit ε R H) (s : Bool) :
    HardOn (clique H (3*m) s) m r ∧ View (clique H (3*m) s) r := by
  obtain ⟨E,hE,keep⟩ := he
  have hE' : E.card ≤ 2^(2*m-4096*r+1) := by exact_mod_cast hE.trans (h.loss hn)
  have ha : 3*m*2^(m-r) ≤ Fintype.card V := by
    rw [hn]
    refine (Nat.mul_le_mul_right _ h.k_pow).trans ?_
    rw [← pow_add,Nat.add_sub_of_le (show r ≤ m by have := h.m_ge; omega)]
  obtain ⟨B,hB,hd,ho⟩ := Unary.ordered_pools ha
  have hf : Fits R E B (clique H (3*m) s) := by
    intro S _ x hx hg i hi j hj hij
    obtain ⟨hr,he⟩ := hg i hi j hj hij
    exact ⟨keep _ _ hr he,fun _ hlt => ho i j hlt _ _ (hx i hi) (hx j hj)⟩
  refine ⟨transfer h.toRoom hu hE' hB hd hf, ?_⟩
  intro F _ W hw
  obtain ⟨P,U,hl,hU,_⟩ := avoid_errors h.toRoom hu hE' hB hd hf hw
    (fun _ : Empty => fun _ => ∅) (by simp) (by simp)
  exact ⟨P,inside R P,U,hl,hU⟩

lemma Across.mono {Q Q' : Family (Fin k) V → Prop} (h : Across R ε k Q)
    (b : ∀ K, Q K → Q' K) : Across R ε k Q' :=
  ⟨h.1,fun H he o s => b _ (h.2 H he o s)⟩

lemma across_bound [LinearOrder V] (h : ScaleOK ε m r) (hn : Fintype.card V = 2^m)
    {Q : Family (Fin (3*m)) V → Prop} (b : ∀ K, HardOn K m r → View K r → Q K) :
    Unary.probability (V := V) (1/2) (fun R => ¬ Across R ε (3*m) Q) ≤ 2 / (2:ℝ)^m := by
  have hm : 2 ≤ m := by have := h.r_ge; have := h.m_ge; omega
  have ht := Unary.clique_probability (V := V) (p := 1/2) (by norm_num) (by norm_num) (3*m)
  rw [hn] at ht
  have hs := add_le_add (ht.trans (first_moment hm))
    (uniform h.toRoom (show m ≤ 2^r by have := h.k_pow; omega) hn)
  refine le_trans (Unary.split_probability (by norm_num) (by norm_num) ?_) (hs.trans ?_)
  · intro R _ _ hbad
    by_cases hc : Unary.hasClique R (3*m)
    · exact .inl hc
    refine .inr fun hu => hbad ⟨hc,?_⟩
    intro H he o s
    exact (ordered h hn hu he s).elim (b _)
  · push_cast
    exact le_of_eq (by ring)

theorem view : ViewGoal := by
  intro ε hε hε'
  filter_upwards [scaleOK hε hε'] with m h
  intro V _ _ hn
  exact across_bound h hn fun _ a b => ⟨a,b⟩

end Ramsey.AdaptiveCode
