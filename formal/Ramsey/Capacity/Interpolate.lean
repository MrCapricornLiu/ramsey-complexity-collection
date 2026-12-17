module
public import Ramsey.Capacity.Local

/-! # Interpolation by single-position tests -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m d n : ℕ} {F : Type} [Field F]

private theorem bit_halve (S : Finset (Vert m)) (hs : 1 < S.card) :
    ∃ (r : Fin m) (b : Bool),
      (S.filter fun x => x r = b).Nonempty ∧
      2 * (S.filter fun x => x r = b).card ≤ S.card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  obtain ⟨r,hr⟩ : ∃ r, x r ≠ y r := by
    by_contra! h
    exact hxy (funext h)
  have h : (S.filter fun w => w r = x r).card + (S.filter fun w => w r = y r).card =
      S.card := by
    have he (w : Vert m) : (¬ w r = x r) ↔ w r = y r := by
      cases ex : x r <;> cases ey : y r <;> cases w r <;> simp_all
    simpa only [he] using card_filter_add_card_filter_not (s:=S) (fun w => w r = x r)
  by_cases hsmall : 2 * (S.filter fun w => w r = x r).card ≤ S.card
  · exact ⟨r, x r, ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩, hsmall⟩
  · exact ⟨r, y r, ⟨y, mem_filter.mpr ⟨hy,rfl⟩⟩, by omega⟩

/-- Interpolate the large child first, then correct the small child
with a single extra literal. -/
theorem local_interpolate (S : Finset (Vert m)) (g : Vert m → F)
    (hs : S.card < 2^(n+1)) : ∃ f, Local f n ∧ ∀ x ∈ S, f x = g x := by
  induction S using Finset.strongInductionOn generalizing g n with
  | _ S ih =>
    by_cases h : S.card ≤ 1
    · by_cases hS : S.Nonempty
      · obtain ⟨x,hx⟩ := hS
        exact ⟨_,Local.const (g x) n,fun y hy => congrArg g (card_le_one.mp h x hx y hy)⟩
      · exact ⟨_,Local.const 0 n,fun y hy => (hS ⟨y,hy⟩).elim⟩
    obtain ⟨r,b,hp,hsmall⟩ := bit_halve S (by omega)
    let P := S.filter fun x => x r = b
    let Q := S.filter fun x => ¬ x r = b
    have he : P.card + Q.card = S.card :=
      card_filter_add_card_filter_not (s:=S) (fun x => x r = b)
    have hpos := card_pos.mpr hp
    change 0 < P.card at hpos
    change 2 * P.card ≤ S.card at hsmall
    have hp' : P ⊂ S := ⟨filter_subset _ _,fun e => by have := card_le_card e; omega⟩
    have hq' : Q ⊂ S := ⟨filter_subset _ _,fun e => by have := card_le_card e; omega⟩
    obtain ⟨f,hf,hfg⟩ := ih Q hq' g (n:=n) (by omega)
    cases n with
    | zero => norm_num at hs; omega
    | succ n =>
      rw [pow_succ] at hs
      obtain ⟨v,hv,hvf⟩ := ih P hp' (fun x => g x - f x) (n:=n) (by omega)
      refine ⟨_,hf.add (hv.mul (local_lit F r b)),?_⟩
      intro x hx
      by_cases hb : x r = b
      · have heq := hvf x (mem_filter.mpr ⟨hx,hb⟩)
        rw [ite_eq_left hb,heq,mul_one]
        abel
      · rw [ite_eq_right hb,mul_zero,add_zero]
        exact hfg x (mem_filter.mpr ⟨hx,hb⟩)

def headBits (ix : Fin d → Fin m) (x : Vert m) : Vert d := fun b => x (ix b)

theorem local_head (F : Type) [Field F] (ix : Fin d → Fin m) (u : Vert d) :
    Local (fun x => if headBits ix x = u then (1:F) else 0) d := by
  have h (S : Finset (Fin d)) :
      Local (fun x : Vert m => ∏ r ∈ S, if x (ix r) = u r then (1:F) else 0) S.card := by
    induction S using Finset.induction_on with
    | empty => simpa using Local.const (m:=m) (1:F) 0
    | insert r S hr ih =>
      rw [card_insert_of_notMem hr]
      convert ih.mul (local_lit F (ix r) (u r)) using 1
      funext x
      rw [prod_insert hr,mul_comm]
  simpa [Fintype.prod_ite_zero, headBits, funext_iff] using h univ

/-- A selector on a finite list, with no leakage to other prefixes. -/
theorem local_single (F : Type) [Field F] (ix : Fin d → Fin m) (S : Finset (Vert m))
    (x : Vert m) (hs : (insert x S).card < 2^(n+1)) :
    ∃ f : Vert m → F, Local f (d+n) ∧ f x = 1 ∧
      (∀ y ∈ S, y ≠ x → f y = 0) ∧ ∀ y, f y ≠ 0 → headBits ix y = headBits ix x := by
  obtain ⟨v,hv,h⟩ := local_interpolate (insert x S) (fun y => if y = x then (1:F) else 0) hs
  refine ⟨_,(local_head F ix (headBits ix x)).mul hv, ?_, ?_, ?_⟩
  · simp [h x (mem_insert_self _ _)]
  · intro y hy hn
    simp [h y (mem_insert_of_mem hy),hn]
  · intro y hy
    by_contra hn
    simp [hn] at hy

end Ramsey.Capacity
