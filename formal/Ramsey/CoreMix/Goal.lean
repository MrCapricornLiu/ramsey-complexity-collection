module
public import Ramsey.CoreLocal.CycleGoal
public import Ramsey.CoreFlow.DrawGoal
public import Ramsey.ReserveJanson.BridgeGoal

/-! # Two posterior scales and the distribution after simultaneous testing -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix
open ReserveJanson (Distribution)
open CoreLocal

variable {I V : Type} [Fintype I] [Fintype V]

/-- One scale tests all the indicated predecessor sets using up to
`exceptions` exceptional draws. -/
structure Test where
  cutoff : ℝ
  atom : ℝ
  height : ℝ
  exceptions : ℕ

def Test.limit (t : Test) (h : ℕ) (η : ℝ) :=
  t.height * (1+η)^h * 2^t.exceptions

def Test.failure (t : Test) (h : ℕ) (D : ℝ) (count : ℝ) :=
  count * ((h:ℝ) * (D*t.atom))^(t.exceptions+1)

def Test.Valid (t : Test) (H : ℝ) :=
  0 ≤ t.atom ∧ 1 ≤ t.height ∧ 2 * H * (2:ℝ)^t.cutoff ≤ t.height * t.atom

/-- Deterministic parameters for the two posterior scales. -/
structure Budget where
  short : Test
  all : Test
  s : ℕ
  list : ℝ
  η : ℝ
  D : ℝ
  θ : ℝ
  τ : ℝ
  L : ℝ
  M : ℝ
  H : ℝ
  ζ : ℝ
  δ : ℝ
  ν : ℝ
  z : ℝ
  T : ℝ

namespace Budget

variable (b : Budget)

def init := b.η + b.D*b.short.atom

def waste (h : ℕ) := deficit h b.θ b.τ b.init b.L b.M

def risk (h : ℕ) := b.waste h +
  b.short.failure h b.D (h * b.list) +
  b.all.failure h b.D (h * 2^h) +
  loss h (factor b.τ) (b.waste h) b.ζ b.init / (16*b.δ^4)

def coeff (h : ℕ) := (factor b.τ)^(h^2) / (1/2)

def error (h : ℕ) := (b.ν + b.δ) * (h:ℝ)^2

def tailCost (h t : ℕ) := ((h:ℝ)+1)^h *
  (b.coeff h * b.H^t * (2:ℝ)^(b.z*t+2*b.error h) * (b.all.limit h b.η)^h)

structure Valid (b : Budget) (h : ℕ) : Prop where
  short : b.short.Valid b.H
  long : b.all.Valid b.H
  ordered : b.short.atom ≤ b.all.atom
  cuts : 0 ≤ b.η ∧ 0 ≤ b.D
  exp : 0 ≤ b.θ ∧ 0 < b.τ ∧ b.τ ≤ 1/2
  active : 0 ≤ b.L ∧ 0 ≤ b.H
  start : b.H * (factor b.τ)^h * (2:ℝ)^b.L ≤ b.short.atom
  room : b.L + b.s ≤ b.short.cutoff
  power : 0 ≤ b.all.cutoff ∧ b.z ≤ b.all.cutoff
  delta : 0 < b.δ
  risk : b.risk h ≤ 1/2
  first : b.coeff h * (b.short.limit h b.η)^h ≤ 3
  last : ∀ t : ℕ, b.s < t → t ≤ h → b.tailCost h t ≤ b.T

end Budget

def Count (I : Type) [Fintype I] (s : ℕ) : ℕ :=
  (univ.filter fun S : Finset I => S.card ≤ s).card

structure Ready (b : Budget) (W B U : Table I V) (p : I → V → ℝ)
    (J P F : I → I → ℝ) (π : I → ℕ) : Prop where
  scales : b.Valid (Fintype.card I)
  list : (Count I b.s : ℝ) ≤ b.list
  weights : Integral W B
  marks : Marking W B J U
  cut : CutAll W b.short.atom b.η b.D
  wider : CutAll W b.all.atom b.η b.D
  prob : ∀ i, Dist (p i) b.H
  inj : Injective π
  start : ∀ j v, 0 < p j v → initial W B p π j v ≤ b.M
  four : mixedC4 p U ≤ b.ζ
  cap : ∀ S, 2 * mass P S ≤ b.z * S.card
  cost : ∀ S, |mass J S - mass P S| ≤ b.ν*(Fintype.card I : ℝ)^2
  reserved : ∀ S, |mass F S - mass P S| ≤ b.ν*(Fintype.card I : ℝ)^2

structure Output (b : Budget) (W : Table I V) (p : I → V → ℝ)
    (F : I → I → ℝ) (w : (I → V) → ℝ) : Prop where
  prob : Distribution w
  active : ∀ z, w z ≠ 0 → ∀ i, 0 < p i (z i)
  live : ∀ z, w z ≠ 0 → ∀ i j, W i j (z i) (z j) ≠ 0
  short : ∀ S : Finset I, S.card ≤ b.s → ∀ a,
    cylinder w S a ≤ 3 * 2^(S.card.choose 2) * ∏ i ∈ S, p i (a i)
  long : ∀ S : Finset I, b.s < S.card → ∀ a,
    cylinder w S a * (2:ℝ)^mass F S ≤ b.T

def JointGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    {b : Budget} {W B U : Table I V} {p : I → V → ℝ}
    {J P F : I → I → ℝ} {π : I → ℕ}, Ready b W B U p J P F π →
    ∃ w : (I → V) → ℝ, Output b W p F w

end Ramsey.CoreMix
