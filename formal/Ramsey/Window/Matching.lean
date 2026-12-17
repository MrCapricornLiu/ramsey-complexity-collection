module
public import Ramsey.Disjoint
public import Ramsey.Union

/-! # Matchings for the edge prescriptions

A failed matching gives a rectangle of sizes j and k with j + k = a + 1.
If t = min j k, then each side can be specified using at most t indices by
taking complements as needed. This lets us use a uniform bound for all
sizes in place of summing a geometric series.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Window.Matching

/-! ## Edge prescriptions on disjoint stars

For each pair of indices we prescribe a vector of edge colors. An empty
rectangle has an exact probability even if the vectors depend on the row.
Both orientations of every queried edge belong to the same factor.
-/

section Cross

variable {V I S : Type}

private def reads (u v x y : V) : Prop := x = u ∧ y = v ∨ x = v ∧ y = u

private theorem same {u v a b x y : V} (h : reads u v x y) (k : reads a b x y)
    (hne : u ≠ b) : u = a ∧ v = b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

private theorem edge_agree {g g' : BitsGraph V} {u v : V}
    (h : ∀ x y, reads u v x y → g x y = g' x y) : edge g u v = edge g' u v := by
  rw [edge, edge, h u v (.inl ⟨rfl,rfl⟩), h v u (.inr ⟨rfl,rfl⟩)]

private theorem flag_all [Fintype S] (P : S → Prop) :
    flag (∀ s, P s) = ∏ s, flag (P s) := by
  simp only [flag, Fintype.prod_ite_zero, prod_const_one]
  split_ifs <;> rfl

private theorem flag_not (p : Prop) : flag (¬p) = 1 - flag p := by
  by_cases h : p <;> simp [flag,h]

variable [Fintype V] [DecidableEq V]

private theorem edge_mass {u v : V} (h : u ≠ v) (c : Bool) :
    (𝔼 g : BitsGraph V, flag (edge g u v = c)) = 1/2 := by
  let flip (g : BitsGraph V) (x y : V) := if x = u ∧ y = v then !(g x y) else g x y
  have hflip : Involutive flip := by
    intro g
    funext x y
    by_cases hxy : x = u ∧ y = v <;> simp [flip,hxy]
  have hcomp (g : BitsGraph V) :
      flag (edge g u v = c) = 1 - flag (edge (flip g) u v = c) := by
    cases c <;> cases h₁ : g u v <;> cases h₂ : g v u <;>
      norm_num [flag,edge,flip,h₁,h₂,h.symm]
  have he := Fintype.expect_bijective flip hflip.bijective _
    (fun g => 1 - flag (edge g u v = c)) hcomp
  rw [expect_sub_distrib, Fintype.expect_const] at he
  linarith

variable [Fintype S]

private theorem star_mass (L : S → V) (v : V) (w : S → Bool)
    (hL : Injective L) (hd : ∀ s, L s ≠ v) :
    (𝔼 g : BitsGraph V, flag (∀ s, edge g (L s) v = w s)) = (1/2:ℝ)^Fintype.card S := by
  let D (s : S) := reads (L s) v
  let f (s : S) (g : BitsGraph V) := flag (edge g (L s) v = w s)
  have dis : ∀ i j x y, D i x y → D j x y → i = j :=
    fun i _ _ _ h k => hL (same h k (hd i)).1
  have loc : ∀ i g g', (∀ x y, D i x y → g x y = g' x y) → f i g = f i g' := by
    intro i g g' he
    unfold f
    rw [edge_agree he]
  simp_rw [flag_all]
  rw [expect_prod_disjoint D f dis loc]
  have h (s : S) : (𝔼 g, f s g) = 1/2 := edge_mass (hd s) (w s)
  simp_rw [h,prod_const,card_univ]

/-- A row is joined to a column if every original edge has the prescribed bit. -/
def Fits (L : I → S → V) (R : I → V) (w : I → S → Bool)
    (g : BitsGraph V) (i j : I) : Prop :=
  ∀ s, edge g (L i s) (R j) = w i s

theorem cut_mass (L : I → S → V) (R : I → V) (w : I → S → Bool)
    (hL : ∀ i i' s s', L i s = L i' s' → i = i' ∧ s = s')
    (hR : Injective R) (hd : ∀ i s j, L i s ≠ R j) (X Y : Finset I) :
    (𝔼 g : BitsGraph V, flag (∀ p : ↥X × ↥Y, ¬ Fits L R w g p.1 p.2)) =
      (1 - (1/2:ℝ)^Fintype.card S)^(X.card * Y.card) := by
  let D (p : ↥X × ↥Y) (x y : V) := ∃ s, reads (L p.1 s) (R p.2) x y
  let f (p : ↥X × ↥Y) (g : BitsGraph V) := flag (¬ Fits L R w g p.1 p.2)
  have dis : ∀ p q x y, D p x y → D q x y → p = q := by
    rintro p q x y ⟨s,h⟩ ⟨t,k⟩
    obtain ⟨h₁,h₂⟩ := same h k (hd _ _ _)
    exact Prod.ext (Subtype.ext (hL _ _ _ _ h₁).1) (Subtype.ext (hR h₂))
  have loc : ∀ p g g', (∀ x y, D p x y → g x y = g' x y) → f p g = f p g' := by
    intro p g g' he
    have hh (s : S) : edge g (L p.1 s) (R p.2) = edge g' (L p.1 s) (R p.2) :=
      edge_agree fun x y h => he x y ⟨s,h⟩
    simp only [f,Fits,hh]
  simp_rw [flag_all]
  rw [expect_prod_disjoint D f dis loc]
  have h (p : ↥X × ↥Y) : (𝔼 g, f p g) = 1 - (1/2:ℝ)^Fintype.card S := by
    simp_rw [f,flag_not]
    rw [expect_sub_distrib,Fintype.expect_const]
    exact congrArg (1 - ·) (star_mass _ _ _ (fun _ _ h => (hL _ _ _ _ h).2) (fun s => hd _ s _))
  simp_rw [h,prod_const,card_univ,Fintype.card_prod,Fintype.card_coe]

end Cross

/-! ## Controlling all Hall obstructions -/

theorem pay {a m : ℕ} (h : a ≤ 2^m) (d : ℕ) :
    (a : ℝ) * (1/2:ℝ)^(m+d) ≤ (1/2:ℝ)^d := by
  rw [pow_add, ← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  rw [div_pow,one_pow,← mul_div_assoc, mul_one, div_le_one (by positivity)]
  exact_mod_cast h

private theorem miss_le {h q n : ℕ} (hx : 2^h * n ≤ q) :
    (1 - (1/2:ℝ)^h)^q ≤ (1/2:ℝ)^n := by
  have hp : (1/2:ℝ)^h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn : (n:ℝ) ≤ q * (1/2:ℝ)^h := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hx
  calc
    _ ≤ Real.exp (-((1/2:ℝ)^h))^q := by
      refine pow_le_pow_left₀ (sub_nonneg.mpr hp) ?_ _
      linarith only [Real.add_one_le_exp (-((1/2:ℝ)^h))]
    _ = Real.exp (q * (-((1/2:ℝ)^h))) := (Real.exp_nat_mul _ q).symm
    _ ≤ Real.exp (n * (-1:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-1)^n := Real.exp_nat_mul _ n
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le

private theorem sides {a j k : ℕ} (hs : j+k = a+1) (hk : 0 < k) :
    a.choose j ≤ a^(min j k) := by
  rcases le_total j k with h|h
  · rw [min_eq_left h]
    exact Nat.choose_le_pow _ _
  · rw [min_eq_right h, ← Nat.choose_symm (show j ≤ a by omega)]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem size_cost {a h j k m : ℕ} (hs : j+k = a+1) (hj : 0 < j) (hk : 0 < k)
    (ha : a ≤ 2^m) (hd : 2^h * (10*m) ≤ a) :
    ((a.choose j * a.choose k : ℕ) : ℝ) * (1 - (1/2:ℝ)^h)^(j*k) ≤ (1/2:ℝ)^(3*m) := by
  let t := min j k
  have hc : a.choose j * a.choose k ≤ 2^(m*t+m*t) := by
    rw [pow_add,pow_mul]
    have h₁ : a.choose j ≤ a^t := sides hs hk
    have h₂ : a.choose k ≤ a^t := by
      simpa only [t,min_comm k j] using sides (show k+j = a+1 by omega) hj
    exact Nat.mul_le_mul (h₁.trans (Nat.pow_le_pow_left ha t))
      (h₂.trans (Nat.pow_le_pow_left ha t))
  have hb : 2^h * (m*t + m*t + 3*m) ≤ j*k := by
    have ht : 1 ≤ t := le_min hj hk
    have h₁ : 3*m ≤ 3*m*t := Nat.le_mul_of_pos_right _ ht
    refine (Nat.mul_le_mul_left (2^h) (show m*t + m*t + 3*m ≤ 5*m*t by nlinarith only [h₁])).trans ?_
    have hl : (2^h * (10*m))*t ≤ (j+k)*t := Nat.mul_le_mul_right _ (hd.trans (by omega))
    have h₂ : j*t ≤ j*k := Nat.mul_le_mul_left j (min_le_right _ _)
    have h₃ : k*t ≤ k*j := Nat.mul_le_mul_left k (min_le_left _ _)
    nlinarith only [hl,h₂,h₃]
  exact (mul_le_mul_of_nonneg_left (miss_le hb) (by positivity)).trans (pay hc _)

variable {I : Type} [Fintype I]

def Perfect (r : I → I → Prop) : Prop := ∃ f : Equiv.Perm I, ∀ i, r i (f i)

private def Blocked (r : I → I → Prop) (j k : ℕ) : Prop :=
  ∃ X Y : Finset I, X.card = j ∧ Y.card = k ∧ ∀ p : ↥X × ↥Y, ¬r p.1 p.2

private theorem obstruction (r : I → I → Prop) (hr : ¬Perfect r) :
    ∃ j : Fin (Fintype.card I), Blocked r (j.val+1) (Fintype.card I - j.val) := by
  let N (i : I) := univ.filter (r i)
  have hf : ¬∀ X : Finset I, X.card ≤ (X.biUnion N).card := by
    intro h
    obtain ⟨f,hi,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp h
    exact hr ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,
      fun i => (mem_filter.mp (hm i)).2⟩
  obtain ⟨X,hX⟩ := not_forall.mp hf
  have hXu := card_le_univ X
  let j : Fin (Fintype.card I) := ⟨X.card-1, by omega⟩
  have hj : X.card = j.val+1 := by unfold j; dsimp; omega
  have hN : Fintype.card I - j.val ≤ (X.biUnion N)ᶜ.card := by
    rw [card_compl]
    omega
  obtain ⟨Y,hY,he⟩ := exists_subset_card_eq hN
  refine ⟨j,X,Y,hj,he,?_⟩
  intro p hp
  exact mem_compl.mp (hY p.2.property)
    (mem_biUnion.mpr ⟨p.1,p.1.property,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]
variable (L : I → S → V) (R : I → V) (w : I → S → Bool)
variable (hL : ∀ i i' s s', L i s = L i' s' → i = i' ∧ s = s')
variable (hR : Injective R) (hd : ∀ i s j, L i s ≠ R j)
include hL hR hd

private theorem blocked_mass (j k : ℕ) :
    (𝔼 g : BitsGraph V, flag (Blocked (Fits L R w g) j k)) ≤
      (((Fintype.card I).choose j * (Fintype.card I).choose k : ℕ) : ℝ) *
        (1 - (1/2:ℝ)^Fintype.card S)^(j*k) := by
  let U (n : ℕ) := (univ : Finset I).powersetCard n
  let P (q : ↥(U j) × ↥(U k)) (g : BitsGraph V) :=
    ∀ p : ↥q.1.val × ↥q.2.val, ¬Fits L R w g p.1 p.2
  have hc : Fintype.card (↥(U j) × ↥(U k)) =
      (Fintype.card I).choose j * (Fintype.card I).choose k := by
    simp only [Fintype.card_prod,Fintype.card_coe,U,card_powersetCard,card_univ]
  rw [← hc]
  apply flag_union_bound _ P
  · rintro g ⟨X,Y,hX,hY,h⟩
    exact ⟨(⟨X,mem_powersetCard.mpr ⟨subset_univ _,hX⟩⟩,
      ⟨Y,mem_powersetCard.mpr ⟨subset_univ _,hY⟩⟩),h⟩
  · rintro ⟨⟨X,hX⟩,⟨Y,hY⟩⟩
    have he := cut_mass L R w hL hR hd X Y
    rw [(mem_powersetCard.mp hX).2,(mem_powersetCard.mp hY).2] at he
    exact he.le

/-- One bucket of columns admits a permutation, with exponentially small failure. -/
theorem failure {m : ℕ} (ha : Fintype.card I ≤ 2^m)
    (hdense : 2^Fintype.card S * (10*m) ≤ Fintype.card I) :
    (𝔼 g : BitsGraph V, flag (¬Perfect (Fits L R w g))) ≤ (1/2:ℝ)^(2*m) := by
  let a := Fintype.card I
  let P (j : Fin a) (g : BitsGraph V) := Blocked (Fits L R w g) (j.val+1) (a-j.val)
  calc
    _ ≤ Fintype.card (Fin a) * (1/2:ℝ)^(3*m) := by
      apply flag_union_bound _ P (fun _ => obstruction _)
      intro j
      exact (blocked_mass L R w hL hR hd (j.val+1) (a-j.val)).trans
        (size_cost (by unfold a at *; omega) (Nat.succ_pos _) (by omega) ha hdense)
    _ ≤ _ := by
      rw [Fintype.card_fin,show 3*m = m + 2*m by omega]
      exact pay ha _

end Ramsey.Window.Matching
