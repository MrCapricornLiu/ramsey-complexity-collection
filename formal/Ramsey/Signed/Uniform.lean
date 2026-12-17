module
public import Ramsey.Signed.Reroll
public import Ramsey.Signed.Scale

/-! # Uniform matching estimates for the internal row graph -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

/-- Controls only need four values per cross position, before forming
their unary products. -/
def digit (j : Fin 4) : ℝ := if j = 0 then 0 else if j = 1 then 1 else if j = 2 then -1 else 3

abbrev Word (r n : ℕ) := Fin r → Fin n → Fin r → Fin 4

variable {r n κ : ℕ}

def decode (w : Word r n) : Unary r n := fun i x => ∏ j, digit (w i x j)

def UniformMatch [NeZero n] (ω : Bits r n) (κ : ℕ) : Prop :=
  ∀ F : Finset (Edge r), F ⊆ edges r → F.Nonempty →
    ∀ w : Word r n, Suppressed ω F (chosen F) (decode w) (tiny κ 256)

theorem match_size (s : Scale r n κ) :
    4*((r*n : ℕ):ℝ) / (n:ℝ)^2 ≤ tiny κ 256 ^ 2 * tiny κ 256 := by
  have hn := s.n0
  have h₄ : 4*(r:ℝ) ≤ (κ:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul (le_trans (by norm_num) s.k64) s.rr (by positivity) s.k0.le
  rw [Nat.cast_mul, tiny_pow, tiny_mul]
  calc
    _ = 4*(r:ℝ) * (1/(n:ℝ)) := by field_simp
    _ ≤ 4*(r:ℝ) * tiny κ 4096 := by
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
        (pow_pos s.k0 _) s.nlo) (by positivity)
    _ ≤ _ := s.spend h₄ (by decide)

theorem match_word_count (s : Scale r n κ) :
    (Fintype.card (Finset (Edge r) × Word r n) : ℝ) ≤
      (κ:ℝ)^(3*(r*n)) := by
  simp only [Fintype.card_prod,Fintype.card_finset,Edge,Word,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_mul _ r r]
  have h₄ : (4:ℝ)^r ≤ (κ:ℝ)^2 := s.base (by norm_num) (by norm_num)
  calc
    _ ≤ (κ:ℝ)^r * (((κ:ℝ)^2)^n)^r :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) s.twor _)
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h₄ _) _)
        (by positivity) (by positivity)
    _ = (κ:ℝ)^(r + 2*(n*r)) := by rw [← pow_mul _ n r, ← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ s.k1
      nlinarith [Nat.mul_le_mul_left r (show 1 ≤ n from s.npos)]

theorem uniform_match_prob [NeZero n] (s : Scale r n κ) :
    (𝔼 ω : Bits r n, mark (¬ UniformMatch ω κ)) ≤ tiny κ 16 := by
  let I := Finset (Edge r) × Word r n
  let P (i : I) (ω : Bits r n) := i.1 ⊆ edges r ∧ i.1.Nonempty ∧
    ¬Suppressed ω i.1 (chosen i.1) (decode i.2) (tiny κ 256)
  have hu (ω : Bits r n) (h : ¬ UniformMatch ω κ) : ∃ i, P i ω := by
    unfold UniformMatch at h
    push Not at h
    obtain ⟨F,hs,hf,w,hw⟩ := h
    exact ⟨(F,w),hs,hf,hw⟩
  have hp (i : I) : (𝔼 ω, mark (P i ω)) ≤ tiny κ (256*(r*n)) := by
    by_cases h : i.1 ⊆ edges r ∧ i.1.Nonempty
    · have hc := chosen_cover i.1
      have ht := suppress_tail hc h.1 (decode i.2) (r*n)
        (s.tiny_pos _) (s.tiny_pos _).le (match_size s)
      have hle : 1 ≤ (chosen i.1).card := card_pos.mpr (hc.nonempty h.2)
      rw [tiny_pow,tiny_pow] at ht
      exact (expect_le_expect (s := univ) fun _ _ =>
        mark_mono (fun h : P i _ => h.2.2)).trans
          (ht.trans (s.tiny_mono (Nat.le_mul_of_pos_right _ hle)))
    · have he (ω) : ¬P i ω := fun hx => h ⟨hx.1,hx.2.1⟩
      simp_rw [fun ω => mark_not (he ω), Fintype.expect_const]
      exact (s.tiny_pos _).le
  refine (mark_union _ P hu hp).trans (s.spend (match_word_count s) ?_)
  have h₀ : 0 < r*n := Nat.mul_pos s.rows s.npos
  omega


end Ramsey.Signed
