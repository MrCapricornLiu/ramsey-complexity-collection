module
public import Ramsey.CoreMix.Enforce
public import Ramsey.CoreMix.Balance

/-! # Consequences of a failed capacity test under any moderate change of measure -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Index Token Tuple Forbidden bucketSize bucketRates bucketCost Opposite Covers)
variable {m L M : ℕ} {d a ε : ℝ} {f : Front} {V : Type}
local notation "q" => bucketSize m
local notation "slots" => (3*m)
variable {graph : BitsGraph V}
  {R : Forbidden (3*m) V} {e : Fin (3*m) → Fin (bucketSize m) → V}
  {A : Table (Fin (3*m)) (Fin (bucketSize m))} {c : Bool}
  {p : Fin (3*m) → Fin (bucketSize m) → ℝ}

def mild (p : Fin slots → Fin q → ℝ) :=
  ∀ i v, 1/(q:ℝ)/2 ≤ p i v ∧ p i v ≤ 2*(1/(q:ℝ))

structure Closed (m L M : ℕ) (d a : ℝ) (f : Front) (graph : BitsGraph V)
    (R : Forbidden (3*m) V) (e : Fin (3*m) → Fin (bucketSize m) → V)
    (A : Table (Fin (3*m)) (Fin (bucketSize m))) : Prop where
  setup : Regime m (bucketSize m) L M f d a
  typical : Typical m L f a graph
  available : AvailablePartition m (bucketSize m) M f.b.ν
  opp : ∃ c, Opposite (edge graph) c R
  covers : Covers R
  inj : Injective (uncurry e)
  mask : Masked f.b R e A

theorem Closed.matrix (cl : Closed m L M d a f graph R e A)
    (hp : ProductLaw p) (hu : mild p) (w : Fin slots → ℝ) :
    ∃ D, Kernel D ∧ mass D univ ≤ inputCost p A + d*(m:ℝ)^2 ∧
      rowDistance D w ≤ inputDeviation p A w + d*(m:ℝ)^2 ∧
      ¬ ∀ U, mass (charge D) U ≤ f.b.z * U.card := by
  obtain ⟨G,hG,g,E,D,T,hT,hd,hs⟩ := cl.available cl.mask.template hp hu w
  have hn : f.b.ν * (Fintype.card (Fin slots):ℝ)^2 ≤ d*(m:ℝ)^2 := by
    rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right cl.setup.rows (sq_nonneg (m:ℝ))]
  obtain ⟨c,hc⟩ := cl.opp
  exact ⟨D,hd.model,hd.cost.trans (add_le_add_right hn _),
    hs.rows.trans (add_le_add_right hn _),
    fails cl.setup cl.typical hc cl.covers cl.inj cl.mask hT hd⟩

theorem Closed.floor (cl : Closed m L M d a f graph R e A)
    (hp : ProductLaw p) (hu : mild p) :
    (2-5*d)*(m:ℝ)^2 ≤ inputCost p A := by
  obtain ⟨D,hd,hb,_,hf⟩ := cl.matrix hp hu (fun _ => 0)
  have hg : 2*f.b.z^2 < mass D univ := lt_of_not_ge fun hm =>
    hf (fun U => control hd.lo cl.setup.valid.z hm (subset_univ U))
  rw [cl.setup.threshold] at hg
  linarith only [hg,hb,sq_nonneg (d*(m:ℝ))]

theorem uniform_mild : mild (m:=m) (uniformLaw slots q) := by
  intro i v
  unfold uniformLaw
  constructor <;> linarith only [show 0 ≤ 1/(q:ℝ) by positivity]

theorem Regime.law (r : Regime m q L M f d a) :
    ProductLaw (uniformLaw slots q) :=
  productLaw_of_dist fun _ => uniform_prob r.positive.2.1 r.usable

theorem Regime.less (r : Regime m q L M f d a) :
    ((slots:ℕ):ℝ)^2 * f.b.init ≤ d * (m:ℝ)^2 := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right r.loss (sq_nonneg (m:ℝ))]

end Ramsey.CoreMix
