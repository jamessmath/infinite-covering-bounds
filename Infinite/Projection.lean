import Infinite.Incidence
open Matrix Finset
namespace Infinite

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {s : ℕ}

/-- Row normalization of the shifted Gram matrix. -/
def Q (s : ℕ) (A : X → Finset I) : Matrix X X ℚ :=
  Matrix.of fun x y => gram (bit A) x y / den s (A x).card

/-- At the trace threshold this normalization is itself symmetric. Its
rows average uniformly over equal signatures. -/
theorem projection (hs : 0 < s) (hv : Fintype.card X = 45*s)
    (hb : Fintype.card I ≤ 21) (A : X → Finset I)
    (size : ∀ i, (univ.filter fun x => i ∈ A x).card = 25*s)
    (pair : ∀ x y, 6 ≤ (A x ∩ A y).card) :
    (∀ x, ∑ y, Q s A x y = 1) ∧ (Q s A)ᵀ = Q s A ∧ Q s A * Q s A = Q s A := by
  obtain ⟨_,deg,diff⟩ := rigidity hs hv hb A size pair
  have row (x) : ∑ y, Q s A x y = 1 := by
    have hd := (minorant hs _ (show 11 ≤ (A x).card by have := deg x; omega)).1
    simp only [Q,of_apply,div_eq_mul_inv,← sum_mul]
    rw [gram_row hv A size x,mul_inv_cancel₀ hd.ne']
  have zero (x y) (h : A x ≠ A y) : Q s A x y = 0 := by
    simp [Q,common,diff _ _ h]
  refine ⟨row,?_,?_⟩
  · ext x y
    rw [transpose_apply]
    by_cases h : A x = A y
    · simp [Q,common,h]
    · rw [zero x y h,zero y x (Ne.symm h)]
  · ext x y
    rw [mul_apply]
    calc
      _ = ∑ z, Q s A x z * Q s A x y := by
        apply sum_congr rfl
        intro z _
        by_cases h : A x = A z
        · simp [Q,common,h]
        · rw [zero x z h,zero_mul,zero_mul]
      _ = _ := by rw [← sum_mul,row,one_mul]
end Infinite
