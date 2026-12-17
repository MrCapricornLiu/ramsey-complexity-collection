module
public import Ramsey.CoreMix.Start
public import Ramsey.ReserveJanson.Bridge

/-! # From a sampled law to support and two projection bounds -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Placement Index Token Tuple Forbidden)
variable {k q L M : ℕ} {V G : Type} [Fintype G] {f : Front}
  {R : Forbidden k V} {e : Fin k → Fin q → V} {A W B : Table (Fin k) (Fin q)}
  {g : Fin k → G} {E : G → G → Prop} {D : Fin k → Fin k → ℝ}
  {T Y : Fin k → Finset (Fin q)} {K : Fin k → Finset (Index k)}
  {active : Fin k → Fin q → Prop} {code : Fin k → Fin q → Token k L}
  {Z : Finset (Token k L)} {U : Token k L → Fin k → Finset (Fin q)} {c : ℝ}
  {z : Token k L} {π : Fin k → ℕ}

def allowance (f : Front) (T : Fin k → Finset (Fin q)) (K : Fin k → Finset (Index k))
    (L : ℕ) (i : Fin k) : ℝ := (1-f.χ) * width T K L i

structure One (f : Front) (R : Forbidden k V) (e : Fin k → Fin q → V)
    (F : Finset (Index k)) (T : Fin k → Finset (Fin q)) (K : Fin k → Finset (Index k))
    (active : Fin k → Fin q → Prop) (code : Fin k → Fin q → Token k L)
    (z : Token k L) (w : Tuple k q → ℝ) : Prop where
  prob : ReserveJanson.Distribution w
  pins : ∀ x, 0 < w x → ∀ i, active i (x i) ∧ ∀ j ∈ K i, z j = code i (x i) j
  live : ∀ x, 0 < w x → ∀ i j, i < j → (i,j) ∉ F → ¬ R i j (e i (x i)) (e j (x j))
  short : ∀ S : Finset (Fin k), S.card ≤ f.b.s → ∀ x,
    ReserveJanson.projection id w S x * (∏ i ∈ S, allowance f T K L i) ≤
      3 * 2^(S.card.choose 2)
  long : ∀ S : Finset (Fin k), f.b.s < S.card → ∀ x,
    ReserveJanson.projection id w S x * 2^ReserveJanson.edges F S ≤ f.b.T

theorem law_cast {X : Type} {i j : Fintype X} {w : X → ℝ}
    (h : @ReserveJanson.Distribution X i w) : @ReserveJanson.Distribution X j w := by
  rwa [Subsingleton.elim j i]

theorem convert_projection {I V : Type} [Fintype I] [Fintype V]
    {i : Fintype (I → V)} (w : (I → V) → ℝ) (S : Finset I) (x : I → V) :
    @ReserveJanson.projection (I → V) I V i id w S x = cylinder w S x := by
  apply Eq.trans _ (ReserveJanson.projection_id w S x)
  exact congrArg (fun j : Fintype (I → V) =>
    @ReserveJanson.projection (I → V) I V j id w S x) (Subsingleton.elim _ _)

omit [Fintype G] in
theorem pay (h : f.Valid k) (sl : Slices M e (retained g E) T K active code Z U)
    {p : Fin k → Fin q → ℝ} (hp : ∀ i v, 0 ≤ p i v)
    (hv : ∀ i v, p i v ≤ flat (U z) i v / (1-f.χ))
    (S : Finset (Fin k)) (x : Tuple k q) :
    (∏ i ∈ S, p i (x i)) * (∏ i ∈ S, allowance f T K L i) ≤ 1 := by
  have h0 := h.keep.1
  rw [← prod_mul_distrib]
  apply prod_le_one₀
  · intro i _
    exact mul_nonneg (hp i _) (mul_nonneg h0.le (by positivity))
  intro i _
  rw [allowance,← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ h0).mp (hv i (x i))) (by positivity))
  rw [flat,sl.size]
  split
  · exact (one_div_mul_cancel (by exact_mod_cast (sl.positive i).ne')).le
  norm_num

theorem one [Nonempty (Fin k)] [Nonempty (Fin q)] (trimStart : PreparedTrimGoal)
    (joint : JointGoal) (h : f.Valid k) (ht : Template A)
    (hh : Annotated f.b R e (reserved g E) A W B)
    (hd : Prepared f.b.ν M A c (flat T) g E D) (hb : ∀ S, mass (charge D) S ≤ f.b.z*S.card)
    (sl : Slices M e (retained g E) T K active code Z U) (hs : Large f T K L)
    (hv : mixedC4 (flat (U z)) (rest A D (reserved g E)) ≤ 2*(f.b.ν+12/(k:ℝ))) :
    ∃ w, One f R e (retained g E) T K active code z w := by
  obtain ⟨Y,π',r,hm⟩ := ready trimStart h ht hh hd hb sl hs hv
  obtain ⟨w,hw⟩ := joint r
  refine ⟨w,law_cast hw.prob,?_,?_,?_,?_⟩
  · intro x hx i
    apply sl.pins z i
    have hp := (hw.active x hx.ne' i).trans_le (hm i (x i))
    by_contra h'
    simp [flat,h'] at hp
  · intro x hx i j hij hn
    apply hh.live i j hij _ _ _ (hw.live x hx.ne' _ _)
    simp [reserved,flag,show ¬ E (g i) (g j) from
      fun a => hn (mem_filter.mpr ⟨mem_univ _,hij,a⟩)]
  · intro S hS x
    have h0 := h.keep.1
    rw [convert_projection]
    have he : 0 ≤ ∏ i ∈ S, allowance f T K L i :=
      prod_nonneg fun i _ => mul_nonneg h0.le (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right (hw.short S hS x) he)
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      (pay h sl (fun j => (r.prob j).nonneg) hm S x)
  intro S hS x
  rw [convert_projection,ReserveJanson.pow_edges hd.irreflexive hd.symmetric]
  exact hw.long S hS x

end Ramsey.CoreMix
