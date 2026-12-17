module
public import Ramsey.Window.Challenge
public import Ramsey.Window.Matching

/-! # A common labeling witnessing both ends for both colors

Match separately in the four tag classes and for every right-hand suffix.
The chosen permutations act on the group index only, keeping the full left
side fixed. A union bound needs no independence between buckets.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset MvPolynomial BinaryRamsey
namespace Ramsey.Window
namespace EndLabel
open Local (Pair Point Bad left right)
open Parity (K)

/-! ## Pairs of names with matching indices

Three tag bits hold the side, selector and kind of witness. A pair in a
specified class fixes both tags (six literals), equates the free group
indices bit by bit, and places no constraints on either suffix.
-/

abbrev Layout (b l m : ℕ) := (Fin 3 ⊕ Fin l) ⊕ Fin b ≃ Fin m
abbrev Tag := Fin 3 → Bool

def tag (side c hard : Bool) : Tag := ![side,c,hard]

variable {b l m : ℕ} (e : Layout b l m)

def parts : Vert m ≃ (Tag × Vert l) × Vert b :=
  ((Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _))

def vertex (side c hard : Bool) (i : Vert b) (s : Vert l) : Vert m :=
  (parts e).symm ((tag side c hard,s),i)

theorem parts_vertex (side c hard : Bool) (i : Vert b) (s : Vert l) :
    parts e (vertex e side c hard i s) = ((tag side c hard,s),i) :=
  (parts e).apply_symm_apply _

theorem vertex_inj {side c hard : Bool} {i j : Vert b} {s t : Vert l}
    (h : vertex e side c hard i s = vertex e side c hard j t) : i = j ∧ s = t := by
  have he := congrArg (parts e) h
  rw [parts_vertex,parts_vertex] at he
  exact ⟨congrArg Prod.snd he,congrArg (fun z => z.1.2) he⟩

theorem sides_ne (c hard : Bool) (i j : Vert b) (s t : Vert l) :
    vertex e false c hard i s ≠ vertex e true c hard j t := by
  intro h
  have he := congrArg (parts e) h
  rw [parts_vertex,parts_vertex] at he
  exact Bool.false_ne_true (congrArg (fun z => z.1.1 0) he)

def point (c hard : Bool) (i : Vert b) (s t : Vert l) : Point m :=
  Sum.elim (vertex e false c hard i s) (vertex e true c hard i t)

theorem left_point (c hard : Bool) (i : Vert b) (s t : Vert l) :
    left (point e c hard i s t) = vertex e false c hard i s := rfl

theorem right_point (c hard : Bool) (i : Vert b) (s t : Vert l) :
    right (point e c hard i s t) = vertex e true c hard i t := rfl

def Region (c hard : Bool) (z : Point m) : Prop :=
  ((parts e (left z)).1.1 = tag false c hard ∧ (parts e (right z)).1.1 = tag true c hard) ∧
    (parts e (left z)).2 = (parts e (right z)).2

theorem point_mem (c hard : Bool) (i : Vert b) (s t : Vert l) :
    Region e c hard (point e c hard i s t) := by
  simp [Region,left_point,right_point,parts_vertex]

theorem of_mem {c hard : Bool} {z : Point m} (h : Region e c hard z) :
    ∃ i s t, z = point e c hard i s t := by
  let x := parts e (left z)
  let y := parts e (right z)
  have hx : left z = vertex e false c hard x.2 x.1.2 := by
    apply (parts e).injective
    rw [parts_vertex]
    exact Prod.ext (Prod.ext h.1.1 rfl) rfl
  have hy : right z = vertex e true c hard x.2 y.1.2 := by
    apply (parts e).injective
    rw [parts_vertex]
    exact Prod.ext (Prod.ext h.1.2 rfl) h.2.symm
  refine ⟨x.2,x.1.2,y.1.2,?_⟩
  funext a
  cases a with
  | inl i => exact congrFun hx i
  | inr i => exact congrFun hy i

section
variable {σ : Type}

private def Test (d : ℕ) (P : (σ → Bool) → Prop) : Prop :=
  ∃ f : MvPolynomial σ K, f.totalDegree ≤ d ∧
    ∀ z, booleanEval f z = if P z then 1 else 0

private theorem Test.ands {p q : ℕ} {P Q : (σ → Bool) → Prop}
    (hp : Test p P) (hq : Test q Q) : Test (p+q) (fun z => P z ∧ Q z) := by
  obtain ⟨f,hf,ef⟩ := hp
  obtain ⟨g,hg,eg⟩ := hq
  refine ⟨f*g,(totalDegree_mul _ _).trans (Nat.add_le_add hf hg),fun z => ?_⟩
  rw [booleanEval,map_mul]
  change booleanEval f z * booleanEval g z = _
  rw [ef,eg]
  by_cases h : P z <;> simp [h]

private theorem Test.vector {n : ℕ} {x y : (σ → Bool) → Fin n → Bool}
    (h : ∀ i, Test 1 (fun z => x z i = y z i)) : Test n (fun z => x z = y z) := by
  unfold Test at h
  choose f hf ef using h
  refine ⟨∏ i, f i,?_,fun z => ?_⟩
  · exact (totalDegree_finsetProd _ _).trans
      ((sum_le_sum (g := fun _ => 1) (fun i _ => hf i)).trans (by simp))
  · rw [booleanEval,map_prod]
    change (∏ i, booleanEval (f i) z) = _
    by_cases hxy : x z = y z
    · rw [ite_eq_left hxy]
      exact prod_eq_one fun i _ => (ef i z).trans (ite_eq_left (congrFun hxy i))
    · rw [ite_eq_right hxy]
      obtain ⟨i,hi⟩ := not_forall.mp (mt funext hxy)
      exact prod_eq_zero (mem_univ i) ((ef i z).trans (ite_eq_right hi))

private theorem Test.lit (i : σ) (c : Bool) : Test 1 (fun z => z i = c) := by
  refine ⟨if c then X i else 1 - X i,?_,fun z => ?_⟩
  · split
    · simp
    · exact (totalDegree_sub _ _).trans (by simp)
  · cases c <;> cases h : z i <;> simp [booleanEval,h]

private theorem Test.eq (i j : σ) : Test 1 (fun z => z i = z j) := by
  refine ⟨1 - (X i - X j),?_,fun z => ?_⟩
  · exact (totalDegree_sub _ _).trans
      (max_le (by simp) ((totalDegree_sub _ _).trans (by simp)))
  · rw [booleanEval,map_sub,map_one,map_sub,eval_X,eval_X]
    cases h : z i <;> cases k : z j <;> simp [h,k]

end

theorem region_poly (c hard : Bool) :
    ∃ f : MvPolynomial (Pair m) K, f.totalDegree ≤ b+6 ∧
      ∀ z, booleanEval f z = if Region e c hard z then 1 else 0 := by
  rw [show b+6 = (3+3)+b by omega]
  change Test ((3+3)+b) (Region e c hard)
  unfold Region
  apply Test.ands
  · apply Test.ands
    · apply Test.vector
      intro i
      exact Test.lit (σ := Pair m) (.inl (e (.inl (.inl i)))) (tag false c hard i)
    · apply Test.vector
      intro i
      exact Test.lit (σ := Pair m) (.inr (e (.inl (.inl i)))) (tag true c hard i)
  · apply Test.vector
    intro i
    exact Test.eq (σ := Pair m) (.inl (e (.inr i))) (.inr (e (.inr i)))

/-! ## The two local certificates

Easy pairs have the wrong edge color everywhere in their region. The hard
region contains only one such pair. Multiplying by its region indicator
therefore turns any certificate for that pair into a singleton indicator.
-/

variable {g : RG m}

private theorem isolated {c : Bool} {z : Point m} {R : Point m → Prop}
    {f : MvPolynomial (Pair m) K} {a d : ℕ} (hd : f.totalDegree ≤ a)
    (hf : ∀ y, booleanEval f y = if R y then 1 else 0)
    (hz : R z) (hs : ∀ y, R y → Bad g c y → y = z)
    (hc : Cert g c z d) : 2*m ≤ a+d := by
  obtain ⟨p,hp,hz',he⟩ := hc
  have hd' : (1-f*p).totalDegree ≤ a+d :=
    (totalDegree_sub _ _).trans (max_le (by simp)
      ((totalDegree_mul _ _).trans (Nat.add_le_add hd hp)))
  have hu (y) : booleanEval (1-f*p) y = 0 ↔ y = z := by
    rw [booleanEval,map_sub,map_one,map_mul,sub_eq_zero]
    change 1 = booleanEval f y * booleanEval p y ↔ y = z
    rw [hf]
    constructor
    · intro hy
      by_cases hr : R y
      · rw [ite_eq_left hr,one_mul] at hy
        exact hs y hr (he y hy.symm)
      · rw [ite_eq_right hr,zero_mul] at hy
        exact (one_ne_zero hy).elim
    · rintro rfl
      rw [ite_eq_left hz,hz',one_mul]
  simpa [Pair,K,two_mul,ZMod.card] using single_zero_bound K z hd' hu

def blank {n : ℕ} : Vert n := fun _ => false

def target (c hard : Bool) (t : Vert l) (i : Vert b) (s : Vert l) : Bool :=
  if hard = true ∧ ¬(i = blank ∧ s = blank ∧ t = blank) then c else !c

def Prescribed (g : RG m) : Prop :=
  ∀ c hard i s t, edge g (vertex e false c hard i s) (vertex e true c hard i t) =
    target c hard t i s

private theorem bad_iff (h : Prescribed e g) (c hard : Bool) (i : Vert b) (s t : Vert l) :
    Bad g c (point e c hard i s t) ↔
      hard = false ∨ (i = blank ∧ s = blank ∧ t = blank) := by
  rw [Bad,left_point,right_point,or_iff_right (sides_ne e c hard i i s t),h]
  by_cases he : i = blank ∧ s = blank ∧ t = blank <;> cases hard <;> simp [target,he]

theorem ends_of_prescribed (he : 3+l+b = m) (hl : bits m = l+1)
    (h : Prescribed e g) : Ends g := by
  intro c
  let z := point e c false blank blank blank
  let w := point e c true blank blank blank
  have mem (k : Bool) := point_mem e c k blank blank blank
  have bad (k : Bool) : Bad g c (point e c k blank blank blank) :=
    (bad_iff e h c k _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)
  refine ⟨z,w,sides_ne e c false _ _ _ _,sides_ne e c true _ _ _ _,bad false,bad true,?_,?_⟩
  · obtain ⟨f,hf,ef⟩ := region_poly e c false
    refine ⟨f,hf.trans (by omega), (ef z).trans (ite_eq_left (mem false)),?_⟩
    intro y hy
    rw [ef] at hy
    by_cases hr : Region e c false y
    · obtain ⟨i,s,t,rfl⟩ := of_mem e hr
      exact (bad_iff e h c false i s t).mpr (.inl rfl)
    · rw [ite_eq_right hr] at hy
      exact (zero_ne_one hy).elim
  · intro d hc
    obtain ⟨f,hf,ef⟩ := region_poly e c true
    have hs (y : Point m) (hr : Region e c true y) (hy : Bad g c y) : y = w := by
      obtain ⟨i,s,t,rfl⟩ := of_mem e hr
      obtain ⟨rfl,rfl,rfl⟩ :=
        ((bad_iff e h c true i s t).mp hy).resolve_left Bool.false_ne_true.symm
      rfl
    have := isolated hf ef (mem true) hs hc
    omega

/-! ## Building one permutation from all bucket matchings -/

abbrev Bucket (l : ℕ) := Bool × Bool × Vert l

private def good (g : RG m) (q : Bucket l) : Prop :=
  Matching.Perfect (Matching.Fits (vertex e false q.1 q.2.1)
    (fun i => vertex e true q.1 q.2.1 i q.2.2) (target q.1 q.2.1 q.2.2) g)

private def relabel (f : Bucket l → Equiv.Perm (Vert b)) : Equiv.Perm (Vert m) :=
  let next : Tag × Vert l → Equiv.Perm (Vert b) :=
    fun u => if u.1 0 then f (u.1 1,u.1 2,u.2) else Equiv.refl _
  (parts e).trans ((Equiv.prodCongrRight next).trans (parts e).symm)

private theorem relabel_left (f : Bucket l → Equiv.Perm (Vert b)) (c hard : Bool)
    (i : Vert b) (s : Vert l) :
    relabel e f (vertex e false c hard i s) = vertex e false c hard i s := by
  simp only [relabel,Equiv.trans_apply,parts_vertex,Equiv.prodCongrRight_apply]
  rfl

private theorem relabel_right (f : Bucket l → Equiv.Perm (Vert b)) (c hard : Bool)
    (i : Vert b) (t : Vert l) :
    relabel e f (vertex e true c hard i t) = vertex e true c hard (f (c,hard,t) i) t := by
  simp only [relabel,Equiv.trans_apply,parts_vertex,Equiv.prodCongrRight_apply]
  rfl

private theorem realizes (he : 3+l+b = m) (hl : bits m = l+1)
    {g : RG m} (h : ∀ q, good e g q) : Both (simple g) := by
  unfold good Matching.Perfect at h
  choose f hf using h
  refine ⟨relabel e f, fun g' hg => ends_of_prescribed e he hl ?_⟩
  have hedge (x y : Vert m) : edge g' x y = edge g (relabel e f x) (relabel e f y) := by
    rw [Bool.eq_iff_iff, ← simple_adj, ← simple_adj, hg]
    rfl
  intro c hard i s t
  rw [hedge,relabel_left,relabel_right]
  exact hf (c,hard,t) i s

include e in
theorem risk (he : 3+l+b = m) (hl : bits m = l+1)
    (hd : 2^(2^l) * (10*m) ≤ 2^b) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬Both G)) ≤ (1/2:ℝ)^m := by
  have hcard : Fintype.card (Bucket l) ≤ 2^m := by
    simp only [Bucket,Fintype.card_prod,Vert,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha : Fintype.card (Vert b) ≤ 2^m := by
    simp only [Vert,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd' : 2^Fintype.card (Vert l) * (10*m) ≤ Fintype.card (Vert b) := by
    simpa [Vert] using hd
  rw [← expect_simple]
  calc
    _ ≤ Fintype.card (Bucket l) * (1/2:ℝ)^(2*m) := by
      apply flag_union_bound _ (fun q g => ¬good e g q)
      · intro g h
        exact not_forall.mp (fun hg => h (realizes e he hl hg))
      · rintro ⟨c,hard,t⟩
        exact Matching.failure (vertex e false c hard) (fun j => vertex e true c hard j t)
          (target c hard t) (fun _ _ _ _ h => vertex_inj e h)
          (fun _ _ h => (vertex_inj e h).1) (fun i s j => sides_ne e c hard i j s t) ha hd'
    _ ≤ _ := by rw [two_mul]; exact Matching.pay hcard m

private theorem room {l : ℕ} (h : 5 ≤ l) : 2*l+9 ≤ 2^l := by
  induction l, h using Nat.le_induction with
  | base => decide
  | succ l _ ih => rw [pow_succ]; omega

theorem dimensions (hm : 64 ≤ m) :
    ∃ l b : ℕ, 3+l+b = m ∧ bits m = l+1 ∧ 2^(2^l) * (10*m) ≤ 2^b := by
  let l := bits m - 1
  have hk : 6 ≤ bits m := Nat.le_log_of_pow_le (by decide : 1 < 2) hm
  have hl : bits m = l+1 := by unfold l; omega
  have hs : 2*l+9 ≤ 2^l := room (by omega)
  have hp : 2^(bits m) ≤ m := Nat.pow_log_le_self _ (by omega)
  rw [hl,pow_succ] at hp
  refine ⟨l,m-(3+l),by omega,hl,?_⟩
  have hu : m < 2^(bits m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  calc
    _ ≤ 2^(2^l) * (2^4 * 2^(bits m+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) hu.le)
    _ = 2^(2^l + (4 + (bits m+1))) := by rw [pow_add _ (2^l),pow_add _ 4]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end EndLabel

theorem both_size {m : ℕ} (hm : 64 ≤ m) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬Both G)) ≤ (1/2:ℝ)^m := by
  obtain ⟨l,b,he,hl,hd⟩ := EndLabel.dimensions hm
  let e : EndLabel.Layout b l m := Fintype.equivOfCardEq (by simp [he])
  exact EndLabel.risk e he hl hd

theorem both :
    ∀ᶠ m : ℕ in Filter.atTop,
      (𝔼 G : SimpleGraph (Vert m), flag (¬Both G)) ≤ (1/2:ℝ)^m :=
  Filter.eventually_atTop.2 ⟨64,fun _ h => both_size h⟩

end Ramsey.Window
