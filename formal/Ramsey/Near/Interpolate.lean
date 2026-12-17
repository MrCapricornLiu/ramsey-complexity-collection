module
public import Ramsey.Near.Dual
public import Ramsey.Near.Columns

/-! # Using one set of coefficients on the original inputs -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset Module Submodule
namespace Ramsey.Near
open Parity (K V Func coord)
open Local Search

variable {m r d : ℕ} {g : RG m} {b : Point m → K}

def base (g : RG m) (b : Point m → K) (z : Point m) :=
  if Bad g false z then b z else 0

def slope (b : Point m → K) (z : Point m) := if left z = right z then 0 else b z

def test (g : RG m) (i : Pairs m) (b : Point m → K) (x : Assignment m) :=
  if Bad g (x none) (readPair i x) then b (readPair i x) else 0

theorem sections (h : ∑ w, b w • col g r w = 0) (hd : 2*m ≤ r+d) :
    base g b ∈ V (Pair m) d ∧ slope b ∈ V (Pair m) (d-1) := by
  have hc : Fintype.card (Pair m) = 2*m := by simp [Pair,two_mul]
  constructor
  · refine dual (r:=r-1) ?_ (by omega)
    intro f hf
    have he := DFunLike.congr_fun h ((⟨f,hf⟩,0) : Check m r)
    rw [LinearMap.sum_apply,LinearMap.zero_apply] at he
    refine Eq.trans ?_ he
    refine sum_congr (by ext; simp) fun w _ => ?_
    by_cases hb : Bad g false w <;> simp [base,col,hb]
  · refine dual (r:=r) ?_ (by omega)
    intro f hf
    have he := DFunLike.congr_fun h ((0,⟨f,hf⟩) : Check m r)
    rw [LinearMap.sum_apply,LinearMap.zero_apply] at he
    refine Eq.trans ?_ he
    refine sum_congr (by ext; simp) fun w _ => ?_
    by_cases hb : left w = right w <;> simp [slope,col,hb]

theorem lift (i : Pairs m) (h : b ∈ V (Pair m) d) :
    (b ∘ readPair i) ∈ V (Variable m) d := by
  obtain ⟨P,hP,rfl⟩ := Parity.V_rep h
  have he : booleanEval (MvPolynomial.rename (view i) P) = booleanEval P ∘ readPair i := by
    funext x
    simp [booleanEval,MvPolynomial.eval_rename,readPair,Function.comp_def]
    rfl
  rw [← he]
  exact booleanEval_mem_rm _ ((MvPolynomial.totalDegree_rename_le _ _).trans hP)

theorem low (i : Pairs m) (h : ∑ w, b w • col g r w = 0)
    (hd : 2*m ≤ r+d) (hd' : 1 ≤ d) : test g i b ∈ V (Variable m) d := by
  have he : test g i b = base g b ∘ readPair i + coord none * (slope b ∘ readPair i) := by
    funext x
    let z := readPair i x
    change (if Bad g (x none) z then b z else 0) = base g b z + coord none x * slope b z
    have ht : ∀ k : K, k+k = 0 := by decide
    by_cases e : left z = right z <;> cases hw : edge g (left z) (right z) <;> cases hx : x none <;>
      simp [base,slope,coord,Bad,e,hw,hx,ht]
  rw [he]
  obtain ⟨h₀,h₁⟩ := sections h hd
  exact Submodule.add_mem _ (lift i h₀)
    (Parity.V_mono _ (by omega) (Parity.mul_V (Parity.coord_V none) (lift i h₁)))

end Ramsey.Near
