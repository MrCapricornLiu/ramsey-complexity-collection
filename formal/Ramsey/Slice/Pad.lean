module
public import Ramsey.Slice.Clique
public import Ramsey.Slice.Independent
public import Ramsey.FirstMoment

/-! # Adding isolated padding as a second Ramsey graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset
namespace Ramsey.Slice

variable {m k : ℕ} {U V : Type}

theorem padding (V : Type) [Fintype V] (hm : 1 ≤ m) (hv : Fintype.card V ≤ 2^m) :
    ∃ P : SimpleGraph V, ∀ T b, Hom P.Adj T b → T.card < 2*m+2 := by
  let k := 2*m+2
  have hexp : 1+m*k < k.choose 2 := by
    unfold k
    rw [Nat.choose_two_right,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (by decide)]
    rw [show 2*m+2-1 = 2*m+1 by omega]
    nlinarith
  have he : 2 * (Fintype.card V : ℝ) ^ k * ((2:ℝ)⁻¹) ^ k.choose 2 < 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
    have hev : (Fintype.card V:ℝ) ≤ 2^m := by exact_mod_cast hv
    calc
      _ ≤ 2 * ((2:ℝ)^m)^k := by gcongr
      _ = (2:ℝ)^(1+m*k) := by rw [pow_add (2:ℝ) 1,pow_one,pow_mul]
      _ < _ := pow_lt_pow_right₀ (by norm_num) hexp
  have hn : ∃ p : BitsGraph V, ¬ RamseyBad (Fin k) p := by
    by_contra! h
    have h' := (ramsey_first V k).trans_lt he
    simp [flag,h] at h'
  obtain ⟨p,hp⟩ := hn
  refine ⟨simple p,fun T b hT => ?_⟩
  by_contra! hlarge
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α:=Fin k) (β:=↥T) (by simpa [k] using hlarge)
  let e : Fin k ↪ V := f.trans (Function.Embedding.subtype _)
  refine hp ⟨e,b,e.injective,fun i j hij => ?_⟩
  have hh : edge p (e i) (e j) = true ↔ b = true :=
    hT _ (f i).property _ (f j).property (e.injective.ne hij)
  exact Bool.eq_iff_iff.mpr hh

def detached (F : Rel U) (P : SimpleGraph V) : Rel (U ⊕ V)
  | .inl u, .inl v => F u v
  | .inr u, .inr v => P.Adj u v
  | _, _ => False

def together (F : Rel U) (P : SimpleGraph V)
    (hs : ∀ ⦃u v⦄, F u v → F v u) (hi : ∀ u, ¬F u u) : SimpleGraph (U ⊕ V) where
  Adj := detached F P
  symm := ⟨by
    rintro (u|u) (v|v) h
    · exact hs h
    · contradiction
    · contradiction
    · exact P.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (u|u)
    · exact hi u
    exact P.loopless.irrefl u⟩

theorem detach {F : Rel U} {P : SimpleGraph V}
    (hf : ∀ S, Hom F S true → S.card < 3*m)
    (hi : ∀ S, Hom F S false → S.card ≤ m-2)
    (hp : ∀ T b, Hom P.Adj T b → T.card < 2*m+2)
    (hm : 2 ≤ m) (W : Finset (U ⊕ V)) (b : Bool)
    (h : Hom (detached F P) W b) : W.card < 3*m := by
  have htot : W.toLeft.card + W.toRight.card = W.card := card_toLeft_add_card_toRight
  have hpr := hp _ _ h.right
  cases b
  · have := hi _ h.left
    omega
  have := hf _ h.left
  rcases W.toLeft.eq_empty_or_nonempty with hn|⟨u,hu⟩
  · rw [hn,card_empty] at htot
    omega
  rcases W.toRight.eq_empty_or_nonempty with hn|⟨v,hv⟩
  · rw [hn,card_empty] at htot
    omega
  exact (show False from h.cross hu hv).elim

end Ramsey.Slice
