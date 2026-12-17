module
public import Ramsey.Spectrum.Bounds
public import Ramsey.Spectrum.Star
public import Ramsey.RankPrimes

/-! # A sharp linear cap in the number of evaluation coordinates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Module
namespace Ramsey.Spectrum

theorem lower_factorial (S : Finset ℕ) (h : ∀ p ∈ S, 2 ≤ p) :
    (S.card+1).factorial ≤ ∏ p ∈ S, p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hz : S.Nonempty
    · let v := S.max' hz
      have hm : v ∈ S := max'_mem _ _
      have le := ih (S.erase v) (erase_ssubset hm) (fun p hp => h p (mem_of_mem_erase hp))
      have hs : S ⊆ Icc 2 v := fun p hp => mem_Icc.mpr ⟨h p hp,le_max' _ _ hp⟩
      have ht := card_le_card hs
      rw [Nat.card_Icc] at ht
      rw [Nat.factorial_succ,← mul_prod_erase S _ hm]
      apply Nat.mul_le_mul (by have := h _ hm; omega)
      rwa [card_erase_add_one hm] at le
    simp [not_nonempty_iff_eq_empty.mp hz]

theorem primes_lt {n d : ℕ} (hn : n ≠ 0) (hd : 0 < d) (hu : n ≤ d.factorial) :
    n.primeFactors.card < d := by
  have h := lower_factorial n.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have he := h.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) n.prod_primeFactors_dvd).trans hu)
  exact lt_of_not_ge fun hn => (Nat.factorial_lt_of_lt hd (Nat.lt_succ_of_le hn)).not_ge he

variable {b l : ℕ} {F : Type} [Field F]

def ball (b l : ℕ) : Finset (Finset (Fin b)) :=
  univ.filter (fun s => s.card ≤ l)

theorem card_ball : (ball b l).card = dim b l := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin b)).powerset
    (range (l+1)) Finset.card
  simp only [mem_range,Nat.lt_succ_iff,← powersetCard_eq_filter,card_powersetCard,
    card_univ,Fintype.card_fin] at h
  rw [powerset_univ] at h
  exact h.symm

def table (l : ℕ) (A : Set (Vert b)) : Matrix ↥(ball b l) ↥A Bool :=
  fun S x => decide (∀ i ∈ S.val, x.val i = true)

def col (l : ℕ) (F : Type) [Field F] (x : Vert b) : ↥(ball b l) → F :=
  fun S => bitMon F S.val x

def cols (l : ℕ) (F : Type) [Field F] (A : Set (Vert b)) :
    Submodule F (↥(ball b l) → F) :=
  Submodule.span F (col l F '' A)

theorem table_rank (l : ℕ) (F : Type) [Field F] (A : Set (Vert b)) :
    bitRank F (table l A) = finrank F (cols l F A) := by
  unfold bitRank cols
  rw [Matrix.rank_eq_finrank_span_cols]
  have h : ((table l A).map (fun b => if b then (1:F) else 0)).col =
      fun x : A => col l F x.val := by
    funext x s
    simp [Matrix.col,table,col,bitMon,prod_ite_zero]
  have hr : Set.range (fun x : A => col l F x.val) = col l F '' A := by
    ext f
    exact ⟨fun ⟨x,hx⟩ => ⟨x,x.property,hx⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
  rw [h,hr]

theorem cols_full (A : Set (Vert b)) :
    Determines (rm F l) A ↔ cols l F Set.univ ≤ cols l F A := by
  constructor
  · intro h
    have hd : ∀ f ∈ (rm F l : Submodule F (Vert b → F)),
        (∀ x ∈ A.toFinite.toFinset, f x = 0) → f = 0 := by
      simpa [Determines] using h
    obtain ⟨T,ht,_,c,hc⟩ := interpolation hd
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    have eq : col l F x = ∑ y ∈ T, c x y • col l F y := by
      funext S
      rw [Finset.sum_apply]
      exact hc _ (Submodule.subset_span ⟨S.val,(mem_filter.mp S.property).2,rfl⟩) x
    rw [eq]
    exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨y,by simpa using ht hy,rfl⟩)
  intro h f hf hx
  have repr : ∃ e : (↥(ball b l) → F) →ₗ[F] F, ∀ x, f x = e (col l F x) := by
    refine Submodule.span_induction
      (p:=fun g _ => ∃ e : (↥(ball b l) → F) →ₗ[F] F, ∀ x, g x = e (col l F x))
      ?_ ⟨0,fun _ => rfl⟩ ?_ ?_ hf
    · rintro _ ⟨S,hs,rfl⟩
      exact ⟨LinearMap.proj ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩,fun _ => rfl⟩
    · rintro u v _ _ ⟨p,hp⟩ ⟨q,hq⟩
      exact ⟨p+q,fun x => by rw [Pi.add_apply,hp,hq]; rfl⟩
    rintro c g _ ⟨q,hq⟩
    exact ⟨c • q,fun x => by rw [Pi.smul_apply,hq]; rfl⟩
  obtain ⟨e,he⟩ := repr
  have hk : cols l F A ≤ LinearMap.ker e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx',rfl⟩
    exact (he x).symm.trans (hx x hx')
  funext x
  exact (he x).trans (hk (h (Submodule.subset_span ⟨x,Set.mem_univ x,rfl⟩)))

theorem determine_cap {A : Set (Vert b)} (h : Determines (rm ℚ l) A) :
    ∃ E : Finset ℕ, E.card < dim b l ∧ (∀ p ∈ E, Nat.Prime p) ∧
      ∀ (F : Type) [Field F], ringChar F ∉ E → Determines (rm F l) A := by
  obtain ⟨a,ha,hb,hc⟩ := rank_certificate ℚ (table l A)
  have hn : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mt Int.cast_eq_zero.mpr ha)
  have hp : 0 < dim b l := by
    rw [← card_ball]
    exact card_pos.mpr ⟨∅,by simp [ball]⟩
  have hr : bitRank ℚ (table l A) ≤ dim b l := (Matrix.rank_le_card_height _).trans
    (by rw [Fintype.card_coe,card_ball])
  refine ⟨_,primes_lt hn hp (hb.trans (Nat.factorial_le hr)),
    fun _ => Nat.prime_of_mem_primeFactors,?_⟩
  intro K _ hK
  have hcast : (a:K) ≠ 0 := by
    intro hzero
    rw [CharP.intCast_eq_zero_iff K (ringChar K),Int.natCast_dvd] at hzero
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hz | hz
    · exact hK (Nat.mem_primeFactors.mpr ⟨hz,hzero,hn⟩)
    exact hn (zero_dvd_iff.mp (hz ▸ hzero))
  have hd : ringChar K ∣ ringChar ℚ := by
    rw [show ringChar ℚ = 0 from ringChar.eq_zero]
    exact dvd_zero _
  have le (T : Set (Vert b)) : finrank K (cols l K T) ≤ finrank ℚ (cols l ℚ T) := by
    rw [← table_rank,← table_rank]
    exact rank_le_of_char_dvd hd _
  have he : finrank K (cols l K (Set.univ : Set (Vert b))) ≤ finrank K (cols l K A) := by
    have hh := hc K hcast
    rw [table_rank,table_rank] at hh
    exact (le _).trans ((Submodule.finrank_mono ((cols_full _).mp h)).trans hh)
  apply (cols_full _).mpr
  exact (Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (Set.image_mono (Set.subset_univ A))) he).ge

theorem cap_solution : CapGoal := by
  intro b l t hl ht ι _ i j hij H z A h hs
  obtain ⟨E,hE,hp,ha⟩ := determine_cap ((star_iff hij h hl ht ℚ).mp hs)
  exact ⟨E,hE,hp,fun F _ he => (star_iff hij h hl ht F).mpr (ha F he)⟩

end Ramsey.Spectrum
