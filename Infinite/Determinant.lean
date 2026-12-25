import Infinite.Groups
open Matrix Finset
namespace Infinite
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A row expansion for an integral diagonal matrix plus a constant matrix.
The weights c clear the denominators in the rank-one correction. -/
theorem det_constant (d c : I → ℤ) (w r : ℤ) (hw : 0 < w)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, c i * d i = w * r) :
    w * (Matrix.of fun i j => diagonal d i j + r).det =
      (w + ∑ i, c i) * ∏ i, d i := by
  let M (S : Finset I) := Matrix.of fun i j => diagonal d i j + if i ∈ S then r else 0
  suffices ∀ S, w * (M S).det = (w + ∑ i ∈ S, c i) * ∏ i, d i by
    simpa [M] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have e : M ∅ = diagonal d := by ext; simp [M]
    rw [e,det_diagonal,sum_empty,add_zero]
  | @insert i S hi ih =>
    let v : I → ℤ := fun _ => r
    let t := w + ∑ j ∈ S, c j
    have ht : 0 < t := add_pos_of_pos_of_nonneg hw (sum_nonneg fun j _ => hc j)
    have comb : ∑ j, c j • (M S) j = t • v := by
      funext k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,M,of_apply,diagonal_apply,
        mul_add,mul_ite,mul_zero,sum_add_distrib, sum_ite_eq',mem_univ,if_true,← sum_filter,
        filter_mem_eq_inter,univ_inter,← sum_mul,hd,t,v]
      ring
    have rel := det_updateRow_sum (M S) i c
    rw [comb,det_updateRow_smul,smul_eq_mul] at rel
    have e : M (insert i S) = (M S).updateRow i ((M S) i + v) := by
      ext j k
      by_cases h : j = i
      · subst j; simp [M,v,hi]
      · simp [M,h,updateRow_ne h]
    rw [e,det_updateRow_add,updateRow_eq_self,sum_insert hi]
    change w * (M S).det = t * ∏ j, d j at ih
    apply mul_left_cancel₀ ht.ne'
    rw [mul_add,ih,show w + (c i + ∑ j ∈ S, c j) = t + c i by unfold t; ring]
    linear_combination w * rel + c i * ih

theorem nonsquare (z : ℤ) : z*z ≠ 5^17*6^6 := by
  intro e
  have a := congrArg Int.natAbs e
  rw [Int.natAbs_mul] at a
  change z.natAbs * z.natAbs = 35595703125000000 at a
  rcases le_or_gt z.natAbs 188668235 with l|l
  · have := Nat.mul_le_mul l l; omega
  · have := Nat.mul_le_mul (show 188668236 ≤ z.natAbs from l) l; omega

theorem quotient_impossible (G : Finset (Finset I)) (bi : Fintype.card I = 21)
    (deg : ∀ T ∈ G, T.card = 11 ∨ T.card = 12)
    (meet : ∀ T ∈ G, ∀ U ∈ G, T ≠ U → (T ∩ U).card = 6)
    (lo : (G.filter fun T => T.card = 11).card = 15)
    (hi : (G.filter fun T => T.card = 12).card = 6) (ng : G.card = 21) : False := by
  let e : G ≃ I := Fintype.equivOfCardEq (by simp [bi,ng])
  let H : Matrix G G ℤ := Matrix.of fun i j => if e j ∈ i.val then 1 else 0
  let d (i : G) : ℤ := if i.val.card = 11 then 5 else 6
  let c (i : G) : ℤ := if i.val.card = 11 then 6 else 5
  have gramEq : H * Hᵀ = Matrix.of fun i j => diagonal d i j + 6 := by
    ext i j
    rw [mul_apply,of_apply]
    have a : ∑ k, H i k * Hᵀ k j = ∑ k : I, if k ∈ i.val ∩ j.val then (1:ℤ) else 0 := by
      apply Fintype.sum_equiv e
      intro x
      simp only [H,of_apply,transpose_apply,mem_inter]
      split_ifs <;> simp_all
    rw [a,sum_boole,filter_mem_eq_inter,univ_inter,diagonal_apply]
    split
    · subst j; rw [inter_self]
      rcases deg i.val i.property with l|l <;> norm_num [d,l]
    · rename_i ne
      rw [meet _ i.property _ j.property (fun h => ne (Subtype.ext h))]
      norm_num
  have sc : ∑ i, c i = 120 := by
    change ∑ i ∈ G.attach, (if i.val.card = 11 then 6 else 5 : ℤ) = 120
    rw [sum_attach G (fun T => if T.card = 11 then (6:ℤ) else 5),sum_ite,sum_const,sum_const]
    have u : G.filter (fun T => ¬ T.card = 11) = G.filter (fun T => T.card = 12) := by
      ext T; by_cases h : T ∈ G
      · simp only [mem_filter,h,true_and]; have := deg T h; omega
      · simp [h]
    rw [u,lo,hi]; norm_num
  have pd : ∏ i, d i = 5^15*6^6 := by
    change ∏ i ∈ G.attach, (if i.val.card = 11 then 5 else 6 : ℤ) = _
    rw [prod_attach G (fun T => if T.card = 11 then (5:ℤ) else 6),prod_ite,prod_const,prod_const]
    have u : G.filter (fun T => ¬ T.card = 11) = G.filter (fun T => T.card = 12) := by
      ext T; by_cases h : T ∈ G
      · simp only [mem_filter,h,true_and]; have := deg T h; omega
      · simp [h]
    rw [u,lo,hi]
  have l := det_constant d c 5 6 (by decide) (by intro i; unfold c; split <;> decide)
    (by intro i; unfold c d; split <;> decide)
  rw [← gramEq,det_mul,det_transpose,sc,pd] at l
  exact nonsquare H.det (by linarith only [l])

/-- The stronger bound with sixfold coverage required only on distinct pairs. -/
theorem pair_lower (s : ℕ) (hs : 0 < s) (X : Type) [Fintype X] [DecidableEq X]
    (hv : Fintype.card X = 45*s) (b : ℕ) (B : Fin b → Finset X)
    (size : ∀ i, (B i).card = 25*s)
    (pair : ∀ x y, x ≠ y → 6 ≤ (sig B x ∩ sig B y).card) : 22 ≤ b := by
  by_contra! hb
  have allPairs (x y : X) : 6 ≤ (sig B x ∩ sig B y).card := by
    by_cases h : x = y
    · subst y
      obtain ⟨z,_,ne⟩ := exists_mem_ne (show 1 < (univ : Finset X).card by
        rw [card_univ,hv]; omega) x
      rw [inter_self]
      exact (pair _ _ ne.symm).trans (card_le_card inter_subset_left)
    exact pair _ _ h
  have sz (i) : (univ.filter fun x => i ∈ sig B x).card = 25*s := by
    simp [sig,size]
  obtain ⟨bi,m,meet,lo,hi,ng,_⟩ := groups hs hv
    (show Fintype.card (Fin b) ≤ 21 by rw [Fintype.card_fin]; omega) (sig B) sz allPairs
  exact quotient_impossible _ bi (fun T ht => (m T ht).imp And.left And.left) meet lo hi ng
end Infinite
