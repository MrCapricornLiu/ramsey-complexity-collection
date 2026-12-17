module
public import Ramsey.Spectrum.Challenge

/-! # A homogeneous system with at most one summand from each of four classes

The input variable t is free except that the computation finishes at zero.
A binary prefix h determines the value -h*t. We use only coefficients
zero and one, including in characteristic two.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Spectrum

variable {h d : ℕ} {F : Type} [Field F]

abbrev Wire (h : ℕ) := Option (Fin 3 × Fin (h+1))
abbrev Kind := Option (Fin 3)
def kind : Wire h → Kind := Option.map Prod.fst
def slot : Wire h → Fin (h+1)
  | none => 0
  | some (_,i) => i

abbrev u (i : Fin (h+1)) : Wire h := some (0,i)
abbrev a (i : Fin (h+1)) : Wire h := some (1,i)
abbrev b (i : Fin (h+1)) : Wire h := some (2,i)

/-- Integer represented by the first i bits of a word of length h. -/
def initialBits (d : ℕ) (i : Fin (h+1)) : ℕ := d / 2^(h-i.val)
def digit (d : ℕ) (i : Fin h) : Bool := decide (initialBits d i.succ % 2 = 1)

theorem next (d : ℕ) (i : Fin h) :
    initialBits d i.succ = 2 * initialBits d i.castSucc + (if digit d i then 1 else 0) := by
  have eq : initialBits d i.castSucc = initialBits d i.succ / 2 := by
    unfold initialBits
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    congr 2
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  rw [eq]
  unfold digit
  simp only [decide_eq_true_eq]
  split <;> omega

/-- The row supports of the binary recurrence. -/
def step (d : ℕ) (i : Fin h) : Finset (Wire h) :=
  let R := {u i.succ,a i.castSucc,b i.castSucc}
  if digit d i then insert none R else R

def Row (d : ℕ) (R : Finset (Wire h)) : Prop :=
  R = {u 0} ∨ R = {u (Fin.last h)} ∨
  (∃ i, R = {a i,u i}) ∨ (∃ i, R = {b i,u i}) ∨ (∃ i : Fin h, R = step d i)

def Kernel (d : ℕ) (x : Wire h → F) : Prop :=
  ∀ R, Row d R → ∑ j ∈ R, x j = 0

theorem step_sum (x : Wire h → F) (i : Fin h) :
    ∑ j ∈ step d i, x j =
    x (u i.succ) + x (a i.castSucc) + x (b i.castSucc) +
      (if digit d i then x none else 0) := by
  by_cases he : digit d i <;> simp [step,he,u,a,b] <;> ring

theorem state (x : Wire h → F) (hx : Kernel d x) (hd : d < 2^h) :
    ∀ i : Fin (h+1), x (u i) = -(initialBits d i : F) * x none := by
  apply Fin.induction
  · have h0 := hx _ (.inl rfl)
    simpa [initialBits,Nat.div_eq_of_lt hd] using h0
  intro i ih
  have ha : x (a i.castSucc) + x (u i.castSucc) = 0 := by
    simpa [u,a] using hx _ (.inr (.inr (.inl ⟨i.castSucc,rfl⟩)))
  have hb : x (b i.castSucc) + x (u i.castSucc) = 0 := by
    simpa [u,b] using hx _ (.inr (.inr (.inr (.inl ⟨i.castSucc,rfl⟩))))
  have he := hx _ (.inr (.inr (.inr (.inr ⟨i,rfl⟩))))
  rw [step_sum] at he
  rw [next]
  split <;> rename_i e <;> simp [e] at he ⊢ <;> linear_combination he - ha - hb + 2*ih

theorem no_kernel (hd : d < 2^h) (hn : (d:F) ≠ 0)
    (x : Wire h → F) (hx : Kernel d x) : x = 0 := by
  have last : x (u (Fin.last h)) = 0 := by simpa using hx _ (.inr (.inl rfl))
  rw [state x hx hd] at last
  have ht : x none = 0 := by simpa [initialBits,hn] using last
  have hu (i : Fin (h+1)) : x (u i) = 0 := by rw [state x hx hd,ht,mul_zero]
  funext j
  rcases j with _ | ⟨k,i⟩
  · exact ht
  fin_cases k
  · exact hu i
  · have ha : x (a i) + x (u i) = 0 := by
      simpa [u,a] using hx _ (.inr (.inr (.inl ⟨i,rfl⟩)))
    rw [hu,add_zero] at ha
    exact ha
  have hb : x (b i) + x (u i) = 0 := by
    simpa [u,b] using hx _ (.inr (.inr (.inr (.inl ⟨i,rfl⟩))))
  rw [hu,add_zero] at hb
  exact hb

def witness (F : Type) [Field F] (d : ℕ) : Wire h → F
  | none => 1
  | some (k,i) => if k = 0 then -(initialBits d i : F) else (initialBits d i : F)

theorem witness_kernel (hd : d < 2^h) (hn : (d:F) = 0) : Kernel d (witness (h:=h) F d) := by
  intro R hr
  rcases hr with rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simp [u,witness,initialBits,Nat.div_eq_of_lt hd]
  · simp [u,witness,initialBits,hn]
  · simp [a,u,witness]
  · simp [b,u,witness]
  rw [step_sum]
  by_cases he : digit d i <;> simp [witness,next,he] <;> ring

end Ramsey.Spectrum
