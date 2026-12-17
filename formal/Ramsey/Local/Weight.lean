module
public import Ramsey.Local.Model

@[expose] public section

/-! # A coarse weight enumerator for binary Reed--Muller words

We encode a word of small weight by a center and the few nonzero
positions in a low-weight information set around that center.
-/

noncomputable section
open Function Finset
open scoped Classical symmDiff
namespace Ramsey.Local

variable {β : Type} [DecidableEq β] {r : ℕ}

private def changeBits (x : β → Bool) (S : Finset β) (i : β) : Bool :=
  if i ∈ S then !(x i) else x i

private theorem changeBits_inv (S : Finset β) :
    Involutive (fun x => changeBits x S) := by
  intro x
  funext i
  by_cases hi : i ∈ S <;> simp [changeBits,hi]

private theorem parity_face (a : β → Bool) (T : Finset β) (hT : r < T.card)
    {f : (β → Bool) → ZMod 2} (hf : f ∈ rm (ZMod 2) r) :
    ∑ S ∈ T.powerset, f (changeBits a S) = 0 := by
  refine Submodule.span_induction (p:=fun u _ => ∑ S ∈ T.powerset, u (changeBits a S) = 0)
    ?_ (by simp) ?_ ?_ hf
  · rintro _ ⟨A,hA,rfl⟩
    obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hA hT)
    refine sum_involution (fun S _ => S ∆ {i}) ?_ ?_ ?_ ?_
    · intro S _
      have h : bitMon (ZMod 2) A (changeBits a (S ∆ {i})) =
          bitMon (ZMod 2) A (changeBits a S) := by
        apply prod_congr rfl
        intro j hj
        have hji : j ≠ i := fun e => hi' (e ▸ hj)
        simp [changeBits,mem_symmDiff,hji]
      rw [h, CharTwo.add_self_eq_zero]
    · intro S _ _ e
      have h := congrArg (fun V => i ∈ V) e
      by_cases hS : i ∈ S <;> simp [mem_symmDiff,hS] at h
    · intro S hS
      rw [mem_powerset] at hS ⊢
      intro j hj
      rcases mem_symmDiff.mp hj with h|h
      · exact hS h.1
      · exact (mem_singleton.mp h.1).symm ▸ hi
    · exact fun S _ => symmDiff_symmDiff_cancel_right _ _
  · intro u v _ _ hu hv
    simp only [Pi.add_apply, sum_add_distrib, hu, hv, add_zero]
  · intro c u _ hu
    simp only [Pi.smul_apply, ← Finset.smul_sum, hu, smul_zero]

variable [Fintype β]

/-- The values at distance at most r from any center determine the word. -/
private theorem ball_info {f : (β → Bool) → ZMod 2} (hf : f ∈ rm (ZMod 2) r)
    (a : β → Bool) (h : ∀ S : Finset β, S.card ≤ r → f (changeBits a S) = 0) : f = 0 := by
  have hall : ∀ n, ∀ T : Finset β, T.card = n → f (changeBits a T) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hT
      by_cases hn : n ≤ r
      · exact h T (hT ▸ hn)
      have hv := parity_face a T (by omega : r < T.card) hf
      rw [sum_eq_single T] at hv
      · exact hv
      · intro S hS he
        exact ih _ (hT ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨mem_powerset.mp hS,he⟩)) S rfl
      · simp
  funext x
  let S := univ.filter (fun i => a i ≠ x i)
  have hs : changeBits a S = x := by
    funext i
    cases ha : a i <;> cases hx : x i <;> simp [S,changeBits,ha,hx]
  exact hs ▸ hall _ S rfl

/-- Restriction to the Hamming ball at the origin determines a word. -/
theorem origin_info {f : (β → Bool) → ZMod 2} (hf : f ∈ rm (ZMod 2) r)
    (h : ∀ S : Finset β, S.card ≤ r → f (fun i => decide (i ∈ S)) = 0) : f = 0 := by
  refine ball_info hf (fun _ => false) fun S hs => ?_
  have e : changeBits (fun _ => false) S = (fun i => decide (i ∈ S)) := by
    funext i
    by_cases hi : i ∈ S <;> simp [changeBits, hi]
  rw [e]
  exact h S hs

private def ball (β : Type) [Fintype β] [DecidableEq β] (r : ℕ) :=
  (univ : Finset β).powerset.filter (fun s => s.card ≤ r)

private def visible (r : ℕ) (f : (β → Bool) → ZMod 2) (a : β → Bool) :=
  (ball β r).filter (fun S => f (changeBits a S) ≠ 0)

private theorem visible_det {f g : (β → Bool) → ZMod 2} (hf : f ∈ rm (ZMod 2) r)
    (hg : g ∈ rm (ZMod 2) r) (a : β → Bool) (h : visible r f a = visible r g a) :
    f = g := by
  apply sub_eq_zero.mp
  refine ball_info ((rm (ZMod 2) r).sub_mem hf hg) a fun S hS => ?_
  have he := congrArg (fun T => S ∈ T) h
  simp [visible,ball,hS] at he
  rw [Pi.sub_apply,sub_eq_zero]
  generalize f (changeBits a S) = u at *
  generalize g (changeBits a S) = v at *
  have ha : u = 0 ↔ u.val = 0 := by simp
  have hb : v = 0 ↔ v.val = 0 := by simp
  apply ZMod.val_injective
  rw [ha,hb] at he
  have hu := u.val_lt
  have hv := v.val_lt
  omega

private theorem visible_light (f : (β → Bool) → ZMod 2) (r : ℕ) :
    ∃ a, (visible r f a).card * 2 ^ Fintype.card β ≤
      (ball β r).card * Fintype.card {x // f x ≠ 0} := by
  have hsum : ∑ a, (visible r f a).card =
      (ball β r).card * Fintype.card {x // f x ≠ 0} := by
    have hh (S : Finset β) : (∑ a, if f (changeBits a S) ≠ 0 then 1 else 0) =
        Fintype.card {x // f x ≠ 0} := by
      rw [Fintype.card_subtype]
      simpa only [Finset.sum_boole,Nat.cast_id] using
        (Fintype.sum_bijective _ (changeBits_inv S).bijective
          (fun a => if f (changeBits a S) ≠ 0 then (1:ℕ) else 0)
          (fun a => if f a ≠ 0 then 1 else 0) (fun _ => rfl))
    have hv (a) : (visible r f a).card =
        ∑ S ∈ ball β r, if f (changeBits a S) ≠ 0 then 1 else 0 := by
      simp only [visible,Finset.sum_boole,Nat.cast_id]
    simp_rw [hv]
    rw [sum_comm]
    simp only [hh,sum_const,nsmul_eq_mul,Nat.cast_id]
  have hs : ∑ a, (visible r f a).card * 2 ^ Fintype.card β ≤
      ∑ _a : β → Bool, (ball β r).card * Fintype.card {x // f x ≠ 0} := by
    rw [← sum_mul, hsum]
    simp [mul_comm]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨a,ha⟩

private theorem pack_sparse {X : Type} {S : Finset X} {t : ℕ} (h : S.card ≤ t) :
    ∃ a : Fin t → Option X, ∀ x, x ∈ S ↔ ∃ i, a i = some x := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin t) by simpa only [Fintype.card_coe,
      Fintype.card_fin] using h)
  let b := fun x : S => some x.val
  refine ⟨extend e b (fun _ => none),fun x => ⟨?_,?_⟩⟩
  · intro hx
    exact ⟨e ⟨x,hx⟩,e.injective.extend_apply b (fun _ => none) _⟩
  · rintro ⟨i,hi⟩
    by_cases h : ∃ y, e y = i
    · obtain ⟨y,rfl⟩ := h
      rw [e.injective.extend_apply] at hi
      exact Option.some.inj hi ▸ y.property
    · rw [extend_apply' _ _ _ h] at hi
      contradiction

/-- Degree-r words of weight w. -/
abbrev Words (β : Type) [Fintype β] [DecidableEq β] (r w : ℕ) :=
  {f : (β → Bool) → ZMod 2 // f ∈ rm (ZMod 2) r ∧ Fintype.card {x // f x ≠ 0} = w}

/-- A low-rate hypothesis gives a convenient power-of-two bound on each weight class. -/
theorem weight_count (r w : ℕ)
    (h : 8*(Fintype.card β+1)*
      (((univ : Finset β).powerset.filter (fun s => s.card ≤ r)).card) ≤ 2^Fintype.card β) :
    Fintype.card (Words β r w) ≤ 2^(Fintype.card β + w/8) := by
  let n := Fintype.card β
  let t := w / (8*(n+1))
  have hx (f : Words β r w) : ∃ a : β → Bool, (visible r f.val a).card ≤ t := by
    obtain ⟨a,ha⟩ := visible_light f.val r
    rw [f.property.2] at ha
    refine ⟨a,(Nat.le_div_iff_mul_le (by positivity : 0 < 8*(n+1))).2 ?_⟩
    apply Nat.le_of_mul_le_mul_right (c:=2^n) _ (by positivity)
    calc
      _ = (visible r f.val a).card * 2^n * (8*(n+1)) := by ring
      _ ≤ (ball β r).card * w * (8*(n+1)) := Nat.mul_le_mul_right _ ha
      _ = w * (8*(n+1) * (ball β r).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left w h
  choose a ha using hx
  choose e he using fun f => pack_sparse (ha f)
  let code := fun f => (a f, e f)
  have hi : Injective code := by
    intro f g heq
    obtain ⟨ha',he'⟩ := Prod.mk.inj heq
    apply Subtype.ext
    refine visible_det f.property.1 g.property.1 (a f) ?_
    ext S
    rw [he f S,ha',he g S,he']
  refine (Fintype.card_le_of_injective code hi).trans ?_
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_option,
    Fintype.card_finset,Fintype.card_fin]
  have h₀ : 2 ^ n + 1 ≤ 2^(n+1) := by
    rw [pow_succ]
    have : 1 ≤ 2^n := Nat.one_le_two_pow
    omega
  calc
    _ ≤ 2^n * (2^(n+1))^t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₀ _)
    _ = 2^(n+(n+1)*t) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.add_le_add_left
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).2
      rw [show (n+1)*t*8 = t * (8*(n+1)) by ring]
      exact Nat.div_mul_le_self w _

end Ramsey.Local
