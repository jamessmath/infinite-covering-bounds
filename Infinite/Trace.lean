import Infinite.Basic
open Finset
namespace Infinite
variable {X I : Type} [Fintype X]

/-- Weighted rational inner product with diagonal weights D. -/
def ip (D f g : X → ℚ) := ∑ x, D x * f x * g x

variable (D : X → ℚ)

theorem ip_symm (f g : X → ℚ) : ip D f g = ip D g f :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem ip_nn (hd : ∀ x, 0 < D x) (f : X → ℚ) : 0 ≤ ip D f f :=
  sum_nonneg fun x _ => by rw [mul_assoc]; exact mul_nonneg (hd x).le (mul_self_nonneg _)

/-- Remove the component parallel to u. Division by zero gives the identity map here. -/
def proj (u f : X → ℚ) (x : X) := f x - ip D f u / ip D u u * u x

theorem ip_proj (u f g : X → ℚ) :
    ip D (proj D u f) g = ip D f g - ip D f u / ip D u u * ip D u g := by
  unfold proj ip
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem proj_norm (u f : X → ℚ) :
    ip D (proj D u f) (proj D u f) = ip D f f - ip D f u ^ 2 / ip D u u := by
  rw [ip_proj, ip_symm D f, ip_proj, ip_symm D u (proj _ _ _), ip_proj,
    ip_symm D u f]
  by_cases h : ip D u u = 0
  · simp [h]
  field_simp
  ring

def energy (S : Finset I) (A : I → X → ℚ) (z f : X → ℚ) :=
  (∑ i ∈ S, ip D f (A i) ^ 2) - 6 * ip D f z ^ 2

def mass (S : Finset I) (A : I → X → ℚ) (z : X → ℚ) :=
  (∑ i ∈ S, ip D (A i) (A i)) - 6 * ip D z z

/-- Project the remaining columns and the negative term. The change in mass is the Rayleigh quotient of the chosen column. -/
theorem pivot [DecidableEq I] (S : Finset I) (i : I) (hi : i ∉ S)
    (A : I → X → ℚ) (z : X → ℚ)
    (h : ∀ f, energy D (insert i S) A z f ≤ ip D f f)
    (ih : ∀ (B : I → X → ℚ) (w : X → ℚ),
      (∀ f, energy D S B w f ≤ ip D f f) → mass D S B w ≤ S.card)
    (hd : ∀ x, 0 < D x) :
    mass D (insert i S) A z ≤ (insert i S).card ∧
    (mass D (insert i S) A z = (insert i S).card →
      energy D (insert i S) A z (A i) = ip D (A i) (A i)) := by
  let u := A i
  let p := proj D u
  have rem := ih (fun j => p (A j)) (p z) (by
    intro f
    have e (g) : ip D f (p g) = ip D (p f) g := by
      unfold p
      rw [ip_symm,ip_proj,ip_proj,ip_symm D g f,ip_symm D u f,ip_symm D u g]
      ring
    have l := h (p f)
    unfold energy at *
    rw [sum_insert hi] at l
    simp only [e]
    have t : ip D (p f) (p f) ≤ ip D f f := by
      unfold p
      rw [proj_norm]
      exact sub_le_self _ (div_nonneg (sq_nonneg _) (ip_nn D hd u))
    linarith only [l,t,sq_nonneg (ip D (p f) (A i))])
  have ident : mass D (insert i S) A z =
      mass D S (fun j => p (A j)) (p z) +
      energy D (insert i S) A z u / ip D u u := by
    unfold mass energy p
    rw [sum_insert hi,sum_insert hi]
    simp only [proj_norm, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ip_symm D z u]
    have e : (∑ j ∈ S, ip D (A j) u ^ 2) = ∑ j ∈ S, ip D u (A j) ^ 2 :=
      sum_congr rfl fun j _ => by rw [ip_symm]
    rw [e, show A i = u from rfl]
    by_cases hn : ip D u u = 0
    · simp [hn]
    field_simp
    ring
  rw [card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one,ident]
  change _ ∧ (_ → energy _ _ _ _ u = ip D u u)
  rcases (ip_nn D hd u).eq_or_lt with hn|hn
  · rw [← hn,div_zero]; constructor <;> intros <;> linarith
  have l := (div_le_iff₀ hn).mpr (show energy D (insert i S) A z u ≤ 1 * ip D u u by
    rw [one_mul]; exact h u)
  constructor
  · linarith
  intro he
  have := (div_eq_iff hn.ne').mp (show energy D (insert i S) A z u / ip D u u = 1 by
    linarith)
  simpa using this

/-- An upper bound for the quadratic form bounds its trace by the number of positive columns. -/
theorem mass_bound (hd : ∀ x, 0 < D x) (S : Finset I) (A : I → X → ℚ) (z : X → ℚ)
    (h : ∀ f, energy D S A z f ≤ ip D f f) : mass D S A z ≤ S.card := by
  classical
  induction S using Finset.induction_on generalizing A z with
  | empty => simp [mass]; linarith [ip_nn D hd z]
  | @insert i S hi ih => exact (pivot D S i hi A z h ih hd).1

variable [Fintype I]

def gram (B : I → X → ℚ) (x y : X) := (∑ i, B i x * B i y) - 6

/-- For a nonnegative shifted Gram matrix with positive row sums, equality forces each normalized column to agree along every positive edge. -/
theorem sharp_trace (B : I → X → ℚ) (hd : ∀ x, 0 < D x)
    (row : ∀ x, ∑ y, gram B x y = D x)
    (hn : ∀ x y, 0 ≤ gram B x y) :
    (∑ x, gram B x x / D x) ≤ (Fintype.card I : ℚ) ∧
    ((∑ x, gram B x x / D x) = (Fintype.card I : ℚ) →
      ∀ i x y, 0 < gram B x y → B i x / D x = B i y / D y) := by
  classical
  let A (i : I) (x : X) := B i x / D x
  let z (x : X) := 1 / D x
  have diag : mass D univ A z = ∑ x, gram B x x / D x := by
    unfold mass ip
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold gram A z
    rw [sub_div]
    simp only [div_eq_mul_inv, sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i _
      field_simp [(hd x).ne']
    · field_simp [(hd x).ne']
  -- Dirichlet energy is the slack in the quadratic form bound.
  have formula (f : X → ℚ) :
      ip D f f - energy D univ A z f =
        ∑ x, ∑ y, gram B x y * (f x - f y)^2 / 2 := by
    have prod (g : X → ℚ) :
        ip D f (fun x => g x / D x) ^ 2 =
        ∑ x, ∑ y, g x * g y * (f x * f y) := by
      unfold ip
      rw [sq,sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      field_simp [(hd x).ne',(hd y).ne']; ring
    have energyEq : energy D univ A z f = ∑ x, ∑ y, gram B x y * (f x * f y) := by
      unfold energy A z
      simp only [prod, mul_sum]
      rw [sum_comm]
      simp_rw [show ∀ x, (∑ i, ∑ y, B i x * B i y * (f x * f y)) =
        ∑ y, ∑ i, B i x * B i y * (f x * f y) from fun _ => sum_comm]
      simp only [gram, sub_mul, sum_sub_distrib, sum_mul, one_mul]
    have left : (∑ x, ∑ y, gram B x y * f x ^ 2) = ip D f f := by
      simp_rw [← sum_mul,row,sq,← mul_assoc]; rfl
    have right : (∑ x, ∑ y, gram B x y * f y ^ 2) = ip D f f := by
      rw [sum_comm, ← left]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        simp only [gram,mul_comm (B _ y)]
    rw [energyEq]
    have e : (∑ x, ∑ y, gram B x y * (f x - f y)^2 / 2) =
        ((∑ x, ∑ y, gram B x y * f x ^ 2) + (∑ x, ∑ y, gram B x y * f y ^ 2)) *
          (2 : ℚ)⁻¹ - ∑ x, ∑ y, gram B x y * (f x * f y) := by
      simp only [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e,left,right]
    ring
  have nn (f : X → ℚ) (x y : X) : 0 ≤ gram B x y * (f x - f y)^2 / 2 :=
    div_nonneg (mul_nonneg (hn _ _) (sq_nonneg _)) (by norm_num)
  have h (f) : energy D univ A z f ≤ ip D f f :=
    sub_nonneg.mp ((formula f).symm ▸ (show 0 ≤ ∑ x, ∑ y, gram B x y * (f x - f y)^2 / 2
      from sum_nonneg fun x _ => sum_nonneg fun y _ => nn f x y))
  rw [← diag]
  refine ⟨mass_bound D hd _ _ _ h, ?_⟩
  intro eq i x y pos
  have t := (pivot D (univ.erase i) i (not_mem_erase _ _) A z
    (by rw [insert_erase (mem_univ _)]; exact h) (mass_bound D hd _) hd).2
  rw [insert_erase (mem_univ _)] at t
  have zero := (formula (A i)).symm.trans (sub_eq_zero.mpr (t eq).symm)
  have zx := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => nn (A i) x y)).mp
    zero x (mem_univ _)
  have zy := (sum_eq_zero_iff_of_nonneg (fun y _ => nn (A i) x y)).mp zx y (mem_univ _)
  apply Classical.byContradiction; intro ne
  exact (ne_of_gt (div_pos (mul_pos pos (sq_pos_of_ne_zero
    (sub_ne_zero.mpr (show A i x ≠ A i y from ne)))) (by norm_num : (0:ℚ)<2))) zy
end Infinite
