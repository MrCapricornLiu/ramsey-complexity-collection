module
public import Ramsey.Redundant.Data

/-! # Two guards and a uniquely forced core of actual clauses -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {n : ℕ}

def g (x : Point (Var n)) := x (.inl false)
def h (x : Point (Var n)) := x (.inl true)
def data (x : Point (Var n)) : Point (Fin n) := fun i => x (.inr i)
def pt (a b : Bool) (v : Point (Fin n)) : Point (Var n) :=
  Sum.elim (fun c => if c then b else a) v

@[simp] theorem g_pt (a b : Bool) (v : Point (Fin n)) : g (pt a b v) = a := rfl
@[simp] theorem h_pt (a b : Bool) (v : Point (Fin n)) : h (pt a b v) = b := rfl
@[simp] theorem data_pt (a b : Bool) (v : Point (Fin n)) : data (pt a b v) = v := rfl

def extra (n : ℕ) : Row (Var n) := {(.inl false,true),(.inl true,true)}

def base (n : ℕ) : Idx n → Row (Var n)
  | .inl (.inl i) => {(.inl true,true),(.inr i,false)}
  | .inl (.inr i) => insert (.inl false,false) <| insert (.inl true,false) <|
      univ.image fun l => (.inr l,decide (l ≠ i))
  | .inr (.inl false) => {(.inl false,true),(.inl true,false)}
  | .inr (.inl true) => univ.image fun l => (.inr l,true)
  | .inr (.inr p) => insert (.inl false,false) <| insert (.inr p.val.1,false) <|
      insert (.inr p.val.2,false) <|
        (univ.filter fun l => l < p.val.2 ∧ l ≠ p.val.1).image fun l => (.inr l,true)

def P (i : Fin n) := failure (base n (.inl (.inl i)))
def R (i : Fin n) := failure (base n (.inl (.inr i)))
def D (n : ℕ) := failure (base n (.inr (.inl false)))
def T (n : ℕ) := failure (base n (.inr (.inl true)))
def E (p : Pair n) := failure (base n (.inr (.inr p)))
def C (n : ℕ) := failure (extra n)

theorem P_iff (i : Fin n) (x : Point (Var n)) :
    P i x ≠ 0 ↔ h x = false ∧ data x i = true := by
  simp [P,base,failure_iff,h,data]

theorem R_iff (i : Fin n) (x : Point (Var n)) :
    R i x ≠ 0 ↔ g x = true ∧ h x = true ∧ Single (data x) i := by
  simp [R,base,failure_iff,g,h,Single,data,ne_eq]
  grind

theorem D_iff (x : Point (Var n)) :
    D n x ≠ 0 ↔ g x = false ∧ h x = true := by
  simp [D,base,failure_iff,g,h]

theorem T_iff (x : Point (Var n)) :
    T n x ≠ 0 ↔ Nil (data x) := by
  simp [T,base,failure_iff,Nil,data]

theorem E_iff (p : Pair n) (x : Point (Var n)) :
    E p x ≠ 0 ↔ g x = true ∧ First (data x) p := by
  simp [E,base,failure_iff,g,First,data]
  grind

theorem C_iff (x : Point (Var n)) :
    C n x ≠ 0 ↔ g x = false ∧ h x = false := by
  simp [C,extra,failure_iff,g,h]

theorem base_cover (n : ℕ) : Covers (base n) := by
  intro x
  by_cases hz : Nil (data x)
  · exact ⟨.inr (.inl true),(T_iff x).mpr hz⟩
  cases hh : h x
  · unfold Nil at hz
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    exact ⟨.inl (.inl i),(P_iff i x).mpr ⟨hh,by simpa using hi⟩⟩
  cases hg : g x
  · exact ⟨.inr (.inl false),(D_iff x).mpr ⟨hg,hh⟩⟩
  rcases split_data (data x) with he | ⟨i,hi⟩ | ⟨p,hp⟩
  · exact False.elim (hz he)
  · exact ⟨.inl (.inr i),(R_iff i x).mpr ⟨hg,hh,hi⟩⟩
  exact ⟨.inr (.inr p),(E_iff p x).mpr ⟨hg,hp⟩⟩

end Ramsey.Redundant
