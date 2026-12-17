module
public import Ramsey.Capacity.Lines

/-! # Single-position tests and full-name indicators -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

abbrev Poly (m : ℕ) (F : Type) [Field F] := MvPolynomial (Positions m × Fin m) F
abbrev Prem (m : ℕ) (F : Type) [Field F] := Set (Poly m F)

variable {m D d e : ℕ} {F : Type} [Field F]
variable {A : Prem m F} {i : Positions m} {p q : Poly m F}
variable {f g : Vert m → F}

abbrev ind (F : Type) [Field F] (i : Positions m) (x : Vert m) : Poly m F :=
  blockIndicator i x

theorem sum_ind (F : Type) [Field F] (i : Positions m) : ∑ x, ind F i x = 1 := by
  let g (r : Fin m) (b : Bool) : Poly m F := if b then X (i,r) else 1 - X (i,r)
  change (∑ x : Fin m → Bool, ∏ r, g r (x r)) = 1
  rw [← Fintype.prod_sum g]
  simp [g]

theorem ind_deg (F : Type) [Field F] (i : Positions m) (x : Vert m) :
    (ind F i x).totalDegree ≤ m := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _r : Fin m, 1 := by
      refine sum_le_sum fun _ _ => ?_
      split
      · simp
      · exact (totalDegree_sub _ _).trans (by simp)
    _ = _ := by simp

theorem zeroline (i : Positions m) (h : 2*m ≤ D) : PC A D 0 := by
  have hm : 0 < m := by have := i.isLt; omega
  let z : Positions m × Fin m := (i, ⟨0,hm⟩)
  have hd : ((X z : Poly m F)^2 - X z).totalDegree ≤ D := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X_pow]; omega
    · rw [totalDegree_X]; omega
  exact zero_of (.boolean z hd)

/-- Replacing a test next to an exact indicator is a PC derivation. -/
structure Acts (i : Positions m) (f : Vert m → F) (d : ℕ) (p : Poly m F) : Prop where
  degree : p.totalDegree ≤ d
  onPoint : ∀ {A : Prem m F} {D : ℕ}, 2*m+d ≤ D → ∀ x : Vert m,
    PC A D (p * ind F i x - f x • ind F i x)

def Local (f : Vert m → F) (d : ℕ) : Prop :=
  ∀ i : Positions m, ∃ p, Acts i f d p

theorem Local.raise (hf : Local f d) (h : d ≤ e) : Local f e := by
  intro i
  obtain ⟨p,hp⟩ := hf i
  exact ⟨p,hp.degree.trans h,fun he => hp.onPoint (by omega)⟩

theorem Local.const (c : F) (d : ℕ) : Local (fun _ : Vert m => c) d := by
  intro i
  refine ⟨C c,by simp,?_⟩
  intro A D h x
  rw [MvPolynomial.smul_eq_C_mul, sub_self]
  exact zeroline i (by omega)

theorem Local.sub (hf : Local f d) (hg : Local g d) :
    Local (fun x => f x - g x) d := by
  intro i
  obtain ⟨p,hp⟩ := hf i
  obtain ⟨q,hq⟩ := hg i
  refine ⟨p-q,(totalDegree_sub _ _).trans (max_le hp.degree hq.degree),?_⟩
  intro A D h x
  convert minus (hp.onPoint (A:=A) h x) (hq.onPoint h x) using 1
  rw [sub_smul, sub_mul]
  abel

theorem Local.add (hf : Local f d) (hg : Local g d) :
    Local (fun x => f x + g x) d := by
  intro i
  obtain ⟨p,hp⟩ := hf i
  obtain ⟨q,hq⟩ := hg i
  refine ⟨p+q,(totalDegree_add _ _).trans (max_le hp.degree hq.degree),?_⟩
  intro A D h x
  convert plus (hp.onPoint (A:=A) h x) (hq.onPoint h x) using 1
  rw [add_smul, add_mul]
  abel

theorem Local.mul (hf : Local f d) (hg : Local g e) :
    Local (fun x => f x * g x) (d + e) := by
  intro i
  obtain ⟨p,hp⟩ := hf i
  obtain ⟨q,hq⟩ := hg i
  refine ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp.degree hq.degree),?_⟩
  intro A D h x
  have hb := ind_deg F i x
  have hs := totalDegree_smul_le (g x) (ind F i x)
  have hc := totalDegree_sub (q * ind F i x) (g x • ind F i x)
  have hm := totalDegree_mul q (ind F i x)
  have h₁ := hp.degree
  have h₂ := hq.degree
  have ht := mulLine (hq.onPoint (A:=A) (D:=D) (by omega) x) p (by omega)
  have hu := scaleLine (g x) (hp.onPoint (A:=A) (D:=D) (by omega) x)
  convert plus ht hu using 1
  rw [mul_assoc, mul_sub, mul_smul_comm, smul_sub, smul_smul, mul_comm (g x)]
  abel

def bit (F : Type) [Field F] (r : Fin m) (x : Vert m) : F := if x r then 1 else 0

theorem local_bit (F : Type) [Field F] (r : Fin m) : Local (bit F r) 1 := by
  intro i
  refine ⟨X (i,r),by simp,?_⟩
  intro A D h x
  let z := (i,r)
  let f (s : Fin m) : Poly m F := if x s then X (i,s) else 1 - X (i,s)
  let q := ∏ s ∈ univ.erase r, f s
  have he : ind F i x = f r * q := (mul_prod_erase univ f (mem_univ r)).symm
  have hq : q.totalDegree ≤ m := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _s ∈ univ.erase r, 1 := by
        refine sum_le_sum fun s _ => ?_
        unfold f
        split
        · simp
        · exact (totalDegree_sub _ _).trans (by simp)
      _ ≤ _ := by simp
  have hm : 0 < m := by have := r.isLt; omega
  have hd : ((X z : Poly m F)^2 - X z).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (by rw [totalDegree_X_pow, totalDegree_X]; omega)
  have ht := mulRight (PC.boolean (A:=A) (D:=D) z (hd.trans (by omega))) q (by omega)
  rw [he]
  cases hxr : x r
  · convert scaleLine (-1) ht using 1
    simp [f, bit, hxr, z]
    ring
  · convert ht using 1
    simp [f, bit, hxr, z]
    ring

theorem local_lit (F : Type) [Field F] (r : Fin m) (b : Bool) :
    Local (fun x : Vert m => if x r = b then (1:F) else 0) 1 := by
  cases b
  · convert (Local.const (m:=m) (1:F) 1).sub (local_bit F r) using 1
    funext x
    cases h : x r <;> simp [h, bit]
  · exact local_bit F r

end Ramsey.Capacity
