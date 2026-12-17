module
public import Ramsey.Window.Weights

/-!
# A support estimate for subcodes of binary Reed–Muller codes

Let `j` denote the dimension of a subcode of degree at most `r` in `n`
variables and let `S` be the size of its support. The main finite inequality
`dimension_support` holds for every `α ≥ 1`. With `w = 2 ^ α - 1` it reads

  `j * w ^ n ≤ S ^ α * w ^ r`.

* The kernel and image of the difference of the two sections split the
  dimension by rank-nullity.
* The first subcode has support in the intersection of the section supports.
  The second has degree at most `r - 1` and support in the union.
  Convexity of the power function combines these bounds.
* For `n > 1`, take `u = √(n log n) / n` and `α = 1 + log (1 + u) / log 2`.
  Then `w = 1 + 2 * u`. The logarithmic estimate in `exponent` rules out
  `S < n ^ 6 * j` for all positive dimensions up to `cutoff n` when `2 * r ≤ n`.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
namespace GrowthProof

open Channel (K Code supp mem_supp support_bound toggle toggle_eq)

variable {α : ℝ}

/-! ## Convexity estimate -/

/-- The weight attached to a degree drop. -/
def w (α : ℝ) : ℝ := (2 : ℝ) ^ α - 1

lemma one_le_w (hα : 1 ≤ α) : 1 ≤ w α := by
  have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (2 : ℝ) by norm_num) hα
  rw [Real.rpow_one] at h
  unfold w
  linarith

lemma w_pos (hα : 1 ≤ α) : 0 < w α := one_pos.trans_le (one_le_w hα)

/-- The power function at `2 * x` and `y` lies below the chord on
`[x, x + y]`. Those two arguments have the same sum as the endpoints. -/
lemma chord (hα : 1 ≤ α) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    w α * x ^ α + y ^ α ≤ (x + y) ^ α := by
  rcases (hx.trans hxy).eq_or_lt with h | hy
  · have hx' := hx.antisymm (hxy.trans h.ge)
    have hpos : 0 < α := by linarith
    simp [← h, ← hx', Real.zero_rpow hpos.ne']
  let t := x / y
  have ht : 0 ≤ t := div_nonneg hx hy.le
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hy).mpr hxy)
  have htxy : t * y = x := div_mul_cancel₀ x hy.ne'
  have hc := (convexOn_rpow hα).2 (show x ∈ Set.Ici (0 : ℝ) from hx)
    (show x + y ∈ Set.Ici (0 : ℝ) from add_nonneg hx hy.le)
  have h₁ := hc ht' ht (by ring)
  have h₂ := hc ht ht' (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (1 - t) * x + t * (x + y) = 2 * x by linarith only [htxy],
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx] at h₁
  rw [show t * x + (1 - t) * (x + y) = y by linarith only [htxy]] at h₂
  unfold w
  linarith only [h₁, h₂]

/-! ## Degree and restriction on the full cube -/

variable {I : Type}

/-- Work over the same ambient cube throughout the induction. The argument
`k` is a strict degree bound, so the space with `k = 0` consists just of zero. -/
def space (s : Finset I) (k : ℕ) : Code (I → Bool) :=
  Submodule.span K {f | ∃ t : Finset I, t ⊆ s ∧ t.card < k ∧ f = bitMon K t}

lemma space_univ [Fintype I] (r : ℕ) :
    space (univ : Finset I) (r + 1) = rm (β := I) K r := by
  unfold space rm
  simp only [subset_univ, true_and, Nat.lt_succ_iff]

lemma space_zero (s : Finset I) : space s 0 = ⊥ := by
  simp [space]

lemma space_empty {k : ℕ} {z : (I → Bool) → K} (hz : z ∈ space ∅ k)
    (x y : I → Bool) : z x = z y := by
  induction hz using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, ht, _, rfl⟩ := hf
    have he : t = ∅ := Finset.subset_empty.mp ht
    simp [he, bitMon]
  | zero => rfl
  | add f g _ _ hf hg => simp [hf, hg]
  | smul a f _ hf => simp [hf]

variable [DecidableEq I]

/-- The section with coordinate `i` set to `false`. -/
def lowSlice (i : I) : ((I → Bool) → K) →ₗ[K] ((I → Bool) → K) where
  toFun f x := f (update x i false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Difference of the two sections. -/
def diff (i : I) : ((I → Bool) → K) →ₗ[K] ((I → Bool) → K) where
  toFun f x := f (update x i true) - f (update x i false)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext x
    simp only [Pi.smul_apply, smul_sub, RingHom.id_apply]

lemma bitMon_outside {t : Finset I} {i : I} (hi : i ∉ t) (x : I → Bool) (b : Bool) :
    bitMon K t (update x i b) = bitMon K t x := by
  unfold bitMon
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

lemma bitMon_inside {t : Finset I} {i : I} (hi : i ∈ t) (x : I → Bool) (b : Bool) :
    bitMon K t (update x i b) = (if b then (1 : K) else 0) * bitMon K (t.erase i) x := by
  rw [← bitMon_outside (notMem_erase i t) x b]
  unfold bitMon
  rw [← mul_prod_erase t _ hi, update_self]

lemma lowSlice_mem {i : I} {s : Finset I} {z : (I → Bool) → K} {k : ℕ}
    (hz : z ∈ space (insert i s) k) : lowSlice i z ∈ space s k := by
  induction hz using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, ht, hk, rfl⟩ := hf
    by_cases hi : i ∈ t
    · have h : lowSlice i (bitMon K t) = 0 := by
        funext x
        change bitMon K t (update x i false) = 0
        simp [bitMon_inside hi]
      rw [h]
      exact zero_mem _
    · have h : lowSlice i (bitMon K t) = bitMon K t :=
        funext fun x => bitMon_outside hi x false
      rw [h]
      exact subset_span ⟨t, (subset_insert_iff_of_notMem hi).mp ht, hk, rfl⟩
  | zero => simp
  | add f g _ _ hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | smul a f _ hf =>
    rw [map_smul]
    exact smul_mem _ _ hf

lemma diff_mem {i : I} {s : Finset I} {z : (I → Bool) → K} {k : ℕ} (hi : i ∉ s)
    (hz : z ∈ space (insert i s) (k + 1)) : diff i z ∈ space s k := by
  induction hz using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, ht, hk, rfl⟩ := hf
    by_cases hit : i ∈ t
    · have h : diff i (bitMon K t) = bitMon K (t.erase i) := by
        funext x
        change bitMon K t (update x i true) - bitMon K t (update x i false) = _
        simp [bitMon_inside hit]
      rw [h]
      have hs := erase_subset_erase i ht
      rw [erase_insert hi] at hs
      apply subset_span
      refine ⟨t.erase i, hs, ?_, rfl⟩
      rw [card_erase_of_mem hit]
      have := card_pos.mpr ⟨i, hit⟩
      omega
    · have h : diff i (bitMon K t) = 0 := by
        funext x
        change bitMon K t (update x i true) - bitMon K t (update x i false) = 0
        simp [bitMon_outside hit]
      rw [h]
      exact zero_mem _
  | zero => simp
  | add f g _ _ hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | smul a f _ hf =>
    rw [map_smul]
    exact smul_mem _ _ hf

lemma ker_update {i : I} {z : (I → Bool) → K} (hz : z ∈ LinearMap.ker (diff i))
    (x : I → Bool) (b : Bool) : z (update x i b) = z x := by
  have h : z (update x i true) = z (update x i false) :=
    sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hz) x)
  have he : z (update x i b) = z (update x i (x i)) := by
    cases b <;> cases x i <;> simp [h]
  rwa [update_eq_self] at he

/-- The subcode whose two sections coincide. -/
def diag (i : I) (U : Code (I → Bool)) : Code (I → Bool) := U ⊓ LinearMap.ker (diff i)

/-- The image of the difference map on the subcode. -/
def image (i : I) (U : Code (I → Bool)) : Code (I → Bool) := U.map (diff i)

lemma diag_le {i : I} {s : Finset I} {U : Code (I → Bool)} {k : ℕ}
    (hU : U ≤ space (insert i s) k) : diag i U ≤ space s k := by
  intro z hz
  have he : lowSlice i z = z := funext fun x => ker_update hz.2 x false
  exact he ▸ lowSlice_mem (hU hz.1)

lemma image_le {i : I} {s : Finset I} {U : Code (I → Bool)} {k : ℕ}
    (hi : i ∉ s) (hU : U ≤ space (insert i s) (k + 1)) : image i U ≤ space s k := by
  rintro _ ⟨z, hz, rfl⟩
  exact diff_mem hi (hU hz)

variable [Fintype I]

lemma rank_split (i : I) (U : Code (I → Bool)) :
    finrank K (diag i U) + finrank K (image i U) = finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker ((diff i).domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, add_comm] at h
  have he : (diag i U).comap U.subtype = (LinearMap.ker (diff i)).comap U.subtype := by
    ext z
    simp [diag, Submodule.mem_comap]
  rw [← he, (Submodule.comapSubtypeEquivOfLe (show diag i U ≤ U from inf_le_left)).finrank_eq] at h
  exact h

/-! ## The two section supports -/

/-- Support of the code after exchanging the two sections of coordinate `i`. -/
def flipped (i : I) (U : Code (I → Bool)) : Finset (I → Bool) :=
  (supp U).map (toggle i).symm.toEmbedding

lemma mem_flipped {i : I} {U : Code (I → Bool)} {x : I → Bool} :
    x ∈ flipped i U ↔ toggle i x ∈ supp U := by
  rw [flipped, mem_map_equiv, Equiv.symm_symm]

lemma diag_supp (i : I) (U : Code (I → Bool)) :
    supp (diag i U) ⊆ supp U ∩ flipped i U := by
  intro x hx
  obtain ⟨z, hz, he⟩ := mem_supp.mp hx
  apply mem_inter.mpr
  refine ⟨mem_supp.mpr ⟨z, hz.1, he⟩, mem_flipped.mpr (mem_supp.mpr ⟨z, hz.1, ?_⟩)⟩
  rwa [toggle_eq, ker_update hz.2]

omit [Fintype I] in
lemma diff_flip (i : I) (z : (I → Bool) → K) (x : I → Bool) :
    diff i z x = if x i then z x - z (toggle i x) else z (toggle i x) - z x := by
  have h : z (update x i (x i)) = z x := by rw [update_eq_self]
  rw [toggle_eq]
  change z (update x i true) - z (update x i false) = _
  cases hx : x i <;> rw [hx] at h <;> simp [h]

lemma image_supp (i : I) (U : Code (I → Bool)) :
    supp (image i U) ⊆ supp U ∪ flipped i U := by
  intro x hx
  obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := mem_supp.mp hx
  apply mem_union.mpr
  by_cases h : z x = 0
  · right
    apply mem_flipped.mpr
    refine mem_supp.mpr ⟨z, hz, fun ht => he ?_⟩
    simp [diff_flip, h, ht]
  · exact Or.inl (mem_supp.mpr ⟨z, hz, h⟩)

/-- Support size raised to the real exponent used in the induction. -/
def sizePow (α : ℝ) (U : Code (I → Bool)) : ℝ := ((supp U).card : ℝ) ^ α

lemma sizePow_nonneg (α : ℝ) (U : Code (I → Bool)) : 0 ≤ sizePow α U :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The intersection and union have combined cardinality twice the original
support. This permits use of the convexity estimate on unnormalized counts. -/
lemma support_split (hα : 1 ≤ α) (i : I) (U : Code (I → Bool)) :
    w α * sizePow α (diag i U) + sizePow α (image i U) ≤
      sizePow α U * (2 : ℝ) ^ α := by
  let A := supp U ∩ flipped i U
  let B := supp U ∪ flipped i U
  have hAB : A ⊆ B := inter_subset_union
  have he : A.card + B.card = 2 * (supp U).card := by
    dsimp [A, B]
    rw [add_comm, card_union_add_card_inter, flipped, card_map, two_mul]
  have h0 : 0 ≤ α := by linarith
  have hw := (w_pos hα).le
  unfold sizePow
  calc
    _ ≤ w α * (A.card : ℝ) ^ α + (B.card : ℝ) ^ α := by
      have hd : ((supp (diag i U)).card : ℝ) ≤ A.card :=
        Nat.cast_le.mpr (card_le_card (diag_supp i U))
      have hi : ((supp (image i U)).card : ℝ) ≤ B.card :=
        Nat.cast_le.mpr (card_le_card (image_supp i U))
      gcongr
    _ ≤ ((A.card : ℝ) + B.card) ^ α :=
      chord hα (by positivity) (Nat.cast_le.mpr (card_le_card hAB))
    _ = _ := by
      rw [← Nat.cast_add, he, Nat.cast_mul, Nat.cast_ofNat,
        Real.mul_rpow (by norm_num) (by positivity), mul_comm]

/-! ## Dimension versus support -/

omit [DecidableEq I] [Fintype I] in
lemma const_rank {U : Code (I → Bool)} {k : ℕ} (hU : U ≤ space ∅ k) :
    finrank K U ≤ 1 := by
  let e : U →ₗ[K] K := {
    toFun := fun z => z.val (fun _ => false)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he : Injective e := by
    intro z y h
    apply Subtype.ext
    funext x
    exact (space_empty (hU z.property) x (fun _ => false)).trans
      (h.trans (space_empty (hU y.property) _ x))
  simpa using LinearMap.finrank_le_finrank_of_injective he

lemma const_size {U : Code (I → Bool)} {k : ℕ} (hU : U ≤ space ∅ k) (hne : U ≠ ⊥) :
    sizePow α U = ((2 : ℝ) ^ α) ^ Fintype.card I := by
  have hu : supp U = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨z, hz, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine mem_supp.mpr ⟨z, hz, fun hx => he ?_⟩
    exact funext fun y => (space_empty (hU hz) y x).trans hx
  rw [sizePow, hu, card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

omit [DecidableEq I] [Fintype I] in
/-- A strict degree bound of zero forces the zero space. -/
lemma zero_case {s : Finset I} {U : Code (I → Bool)} (hU : U ≤ space s 0) : U = ⊥ :=
  eq_bot_iff.mpr (by rwa [space_zero] at hU)

/-- The two powers of `2 ^ α` account for the coordinates outside the
active set `s`, since the dimension is unchanged by adding dummy variables
while the support doubles for each one. -/
lemma weighted (hα : 1 ≤ α) {s : Finset I} {k : ℕ} {U : Code (I → Bool)}
    (hU : U ≤ space s k) :
    (finrank K U : ℝ) * w α ^ (s.card + 1) * ((2 : ℝ) ^ α) ^ Fintype.card I ≤
      sizePow α U * w α ^ k * ((2 : ℝ) ^ α) ^ s.card := by
  have hw := w_pos hα
  induction s using Finset.induction_on generalizing U k with
  | empty =>
    by_cases hzero : U = ⊥
    · rw [Submodule.finrank_eq_zero.mpr hzero, Nat.cast_zero, zero_mul, zero_mul]
      have := sizePow_nonneg α U
      positivity
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h => hzero (zero_case (h ▸ hU)))
    have hd : (finrank K U : ℝ) ≤ 1 := by exact_mod_cast const_rank hU
    have hpow : w α ^ 1 ≤ w α ^ k := pow_le_pow_right₀ (one_le_w hα) hk
    rw [const_size hU hzero, card_empty, pow_zero, mul_one, mul_comm (_ ^ Fintype.card I)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_left (by positivity) hd).trans hpow
  | @insert i s hi ih =>
    cases k with
    | zero =>
      rw [Submodule.finrank_eq_zero.mpr (zero_case hU), Nat.cast_zero, zero_mul, zero_mul]
      have := sizePow_nonneg α U
      positivity
    | succ k =>
      -- The factor w on the image compensates for its smaller degree bound.
      -- The remaining factor on the diagonal matches the chord inequality.
      have hA := mul_le_mul_of_nonneg_left (ih (diag_le hU)) hw.le
      have hB := mul_le_mul_of_nonneg_left (ih (image_le hi hU)) hw.le
      have hS := mul_le_mul_of_nonneg_right (support_split hα i U)
        (show 0 ≤ w α ^ (k + 1) * ((2 : ℝ) ^ α) ^ s.card by positivity)
      rw [← rank_split i U, Nat.cast_add, card_insert_of_notMem hi]
      simp only [pow_succ] at hA hB hS ⊢
      linarith only [hA, hB, hS]

/-- Dimension-support estimate for every real exponent at least one.
This form has no denominators or restriction on the degree. -/
lemma dimension_support {r : ℕ} {U : Code (I → Bool)} (hU : U ≤ rm (β := I) K r)
    (hα : 1 ≤ α) :
    (finrank K U : ℝ) * w α ^ Fintype.card I ≤ ((supp U).card : ℝ) ^ α * w α ^ r := by
  rw [← space_univ] at hU
  have h := weighted hα hU
  rw [card_univ, pow_succ, pow_succ, sizePow] at h
  have hw := w_pos hα
  apply le_of_mul_le_mul_right _ (show 0 < w α * ((2 : ℝ) ^ α) ^ Fintype.card I by positivity)
  linarith only [h]

/-! ## An explicit exponent for the window -/

open Real

lemma log_quadratic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 ≤ log (1 + x) := by
  have hp : 0 < 1 + x := by positivity
  refine le_trans ?_ (one_sub_inv_le_log_of_pos hp)
  field_simp
  linarith only [pow_nonneg hx 3]

lemma log_half {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x / 2 ≤ log (1 + x) := by
  have hp : 0 < 1 + x := by positivity
  refine le_trans ?_ (one_sub_inv_le_log_of_pos hp)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx' hx]

/-- Parameterize the exponent to obtain the exact weight `w α = 1 + 2 * u`. -/
lemma exponent_aux {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ α : ℝ, 1 ≤ α ∧ α ≤ 2 ∧ (α - 1) * log 2 ≤ u ∧
      u / 2 ≤ α - 1 ∧ 2 * u - (2 * u) ^ 2 ≤ log (w α) := by
  have h2 := log_pos (show 1 < (2 : ℝ) by norm_num)
  have hp : 0 < 1 + u := by positivity
  let δ := log (1 + u) / log 2
  have hd : 0 ≤ δ := div_nonneg (log_nonneg (by linarith)) h2.le
  have hd' : δ ≤ 1 := (div_le_one h2).mpr (log_le_log hp (by linarith))
  have he : δ * log 2 = log (1 + u) := div_mul_cancel₀ _ h2.ne'
  have hw : w (1 + δ) = 1 + 2 * u := by
    unfold w
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show log 2 * (1 + δ) = log 2 + log (1 + u) by linarith only [he],
      exp_add, exp_log (by norm_num), exp_log hp]
    ring
  refine ⟨1 + δ, by linarith, by linarith, ?_, ?_, ?_⟩
  · linarith only [he, log_le_sub_one_of_pos hp]
  · have hlog : log 2 ≤ 1 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [log_half hu hu', he, mul_le_mul_of_nonneg_left hlog hd]
  · rw [hw]
    exact log_quadratic (by positivity)

/-- Choosing `u = √(n log n) / n` makes the loss in the logarithmic
approximation at most two powers of `n`. The cutoff provides at least fifty. -/
lemma exponent {n : ℝ} (hn : 1 < n) :
    ∃ α : ℝ, 1 ≤ α ∧
      6 * α * log n + (α - 1) * (n * log 2 - 100 * Real.sqrt (n * log n)) <
        n / 2 * log (w α) := by
  have hn' := one_pos.trans hn
  have hl := log_pos hn
  let R := Real.sqrt (n * log n)
  let u := R / n
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hr2 : R ^ 2 = n * log n := Real.sq_sqrt (by positivity)
  have hrn : R ≤ n := by
    apply le_of_sq_le_sq _ hn'.le
    linarith only [hr2, hn', mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hn') hn'.le]
  have hu : 0 ≤ u := div_nonneg hr hn'.le
  have hu' : u ≤ 1 := (div_le_one hn').mpr hrn
  have hun : u * n = R := div_mul_cancel₀ _ hn'.ne'
  have hur : u * R = log n := by
    apply mul_right_cancel₀ hn'.ne'
    linarith only [hr2, congrArg (· * R) hun]
  have hu2 : n * u ^ 2 = log n := by
    linarith only [hur, congrArg (· * u) hun]
  obtain ⟨α, hα, ha, hb, hc, hd⟩ := exponent_aux hu hu'
  refine ⟨α, hα, ?_⟩
  change 6 * α * log n + (α - 1) * (n * log 2 - 100 * R) < _
  linarith only [hl, hur, hu2, mul_le_mul_of_nonneg_right ha hl.le,
    mul_le_mul_of_nonneg_left hb hn'.le, mul_le_mul_of_nonneg_right hc hr,
    mul_le_mul_of_nonneg_left hd hn'.le]

lemma cutoff_log (n : ℕ) : log (cutoff n) =
    n * log 2 - 100 * Real.sqrt (n * log n) := by
  rw [cutoff, log_mul (by positivity) (by positivity), log_pow, log_exp]
  ring

/-- Numeric consequence of the dimension-support bound in the window. -/
lemma growth_numeric {n r : ℕ} (hn : 2 ≤ n) (hr : 2 * r ≤ n)
    {j S : ℝ} (hj : 0 ≤ j) (hS : 0 ≤ S) (hlim : j ≤ cutoff n)
    (hpow : ∀ α : ℝ, 1 ≤ α → j * w α ^ n ≤ S ^ α * w α ^ r) :
    (n : ℝ) ^ 6 * j ≤ S := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 := one_pos.trans hn'
  by_contra! hsmall
  have hj' : 0 < j := hj.lt_of_ne (by
    intro h
    rw [← h, mul_zero] at hsmall
    exact hS.not_gt hsmall)
  obtain ⟨α, hα, hgap⟩ := exponent hn'
  have hw := w_pos hα
  have hbound : j * w α ^ n ≤ ((n : ℝ) ^ 6 * j) ^ α * w α ^ r :=
    (hpow α hα).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hS hsmall.le (by linarith)) (by positivity))
  have hlog := log_le_log (show 0 < j * w α ^ n by positivity) hbound
  rw [log_mul hj'.ne' (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_mul (by positivity) hj'.ne', log_pow, log_pow] at hlog
  have hjlim := log_le_log hj' hlim
  rw [cutoff_log] at hjlim
  have hr' : 2 * (r : ℝ) ≤ n := by exact_mod_cast hr
  push_cast at hlog
  linarith only [hlog, hgap, mul_le_mul_of_nonneg_left hjlim (sub_nonneg.mpr hα),
    mul_le_mul_of_nonneg_right hr' (log_nonneg (one_le_w hα))]

/-- The estimate holds for every number of variables. For fewer than two variables,
the elementary support bound suffices. -/
lemma grows_at {n r : ℕ} (hc : Fintype.card I = n) (hr : 2 * r ≤ n) :
    Channel.Growth (rm (β := I) K r) (cutoff n) ((n : ℝ) ^ 6) := by
  subst n
  intro U hU hlim
  by_cases hn : 2 ≤ Fintype.card I
  · exact growth_numeric hn hr (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlim
      (fun _ hα => dimension_support hU hα)
  have hsmall : (Fintype.card I : ℝ) ≤ 1 := by
    exact_mod_cast (show Fintype.card I ≤ 1 by omega)
  have hpow : (Fintype.card I : ℝ) ^ 6 ≤ 1 :=
    pow_le_one₀ (Nat.cast_nonneg _) hsmall
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hpow).trans (Nat.cast_le.mpr (support_bound U))

end GrowthProof

/-- Generalized support growth in the Reed--Muller dimension window. -/
theorem grows : SupportGoal := by
  exact Filter.Eventually.of_forall fun _ _ _ _ hc _ hr => GrowthProof.grows_at hc hr

end Ramsey.Window
