import Infinite.Five
import Infinite.Trace
open Finset
namespace Infinite
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
variable {s b : ℕ}

def sig (B : I → Finset X) (x : X) := univ.filter fun i => x ∈ B i

/-- Extend to a pair and derive twice. The diagonal case is included. -/
theorem six (hs : 0 < s) (hv : Fintype.card X = 45*s)
    (B : Fin b → Finset X) (h : Covers (25*s) 4 B) (x y : X) :
    6 ≤ (sig B x ∩ sig B y).card := by
  obtain ⟨P,hp,_,pc⟩ := exists_subsuperset_card_eq (subset_univ ({x,y} : Finset X))
    (show ({x,y} : Finset X).card ≤ 2 from (card_insert_le _ _).trans (by simp))
    (by rw [card_univ,hv]; omega)
  let U := univ \ P
  let T := univ.filter fun i => P ⊆ B i
  have st : T ⊆ sig B x ∩ sig B y := by
    intro i hi
    have e := hp.trans (mem_filter.mp hi).2
    simp [sig,e (by simp : x ∈ ({x,y} : Finset X)),e (by simp : y ∈ ({x,y} : Finset X))]
  apply le_trans _ (card_le_card st)
  by_contra! ht
  apply five U T (fun z => sig B z ∩ T) (25*s-2) (by omega)
  · unfold U
    rw [card_sdiff (subset_univ _),card_univ,hv,pc]; omega
  · exact fun _ _ => inter_subset_right
  · intro i hi
    have e : (U.filter fun z => i ∈ sig B z ∩ T) = B i \ P := by
      ext z; simp [U,sig,hi,and_comm]
    rw [e,card_sdiff (mem_filter.mp hi).2,h.1,pc]
  intro z _ w _
  obtain ⟨S,he,_,sc⟩ := exists_subsuperset_card_eq (subset_univ (insert z (insert w P)))
    (show (insert z (insert w P)).card ≤ 4 by
      have := card_insert_le z (insert w P); have := card_insert_le w P; omega)
    (by rw [card_univ,hv]; omega)
  obtain ⟨i,hi⟩ := h.2 S sc
  have e := he.trans hi
  have ti : i ∈ T := mem_filter.mpr ⟨mem_univ _,fun a ha => e (by simp [ha])⟩
  exact ⟨i, by simp [sig,ti,e (by simp : z ∈ insert z (insert w P))],
    by simp [sig,ti,e (by simp : w ∈ insert z (insert w P))]⟩

def bit (A : X → Finset I) (i : I) (x : X) : ℚ := if i ∈ A x then 1 else 0

omit [Fintype X] [DecidableEq X] in
theorem common (A : X → Finset I) (x y : X) :
    gram (bit A) x y = ((A x ∩ A y).card : ℚ) - 6 := by
  have e (i) : bit A i x * bit A i y = if i ∈ A x ∩ A y then (1:ℚ) else 0 := by
    simp only [bit,mem_inter]; split_ifs <;> simp_all
  simp only [gram,e,sum_boole, filter_mem_eq_inter,univ_inter]

def den (s d : ℕ) : ℚ := s * (25*(d:ℚ)-270)

/-- The integral degree minorant after multiplying by 5s, with both equality cases. -/
theorem minorant (hs : 0 < s) (d : ℕ) (hd : 11 ≤ d) :
    0 < den s d ∧
    (49 - 4*(d:ℚ)) ≤ 5*s*((d-6:ℚ)/den s d) ∧
    (49 - 4*(d:ℚ) = 5*s*((d-6:ℚ)/den s d) → d = 11 ∨ d = 12) := by
  have h : (11:ℚ) ≤ d := by exact_mod_cast hd
  have p : 0 < den s d := mul_pos (by exact_mod_cast hs) (by linarith)
  refine ⟨p,?_⟩
  rw [← mul_div_assoc, le_div_iff₀ p, eq_div_iff p.ne']
  rcases (show d = 11 ∨ d = 12 ∨ 13 ≤ d by omega) with rfl|rfl|l
  · norm_num [den]; linarith
  · norm_num [den]; linarith
  have h13 : (13:ℚ) ≤ d := by exact_mod_cast l
  have t := mul_pos (show (0:ℚ) < s by exact_mod_cast hs)
    (mul_pos (show (0:ℚ) < d-11 by linarith) (show (0:ℚ) < d-12 by linarith))
  unfold den
  constructor
  · linarith
  · intro; exfalso; linarith

omit [DecidableEq X] [Fintype I] in
theorem intersections (A : X → Finset I) (k : ℕ)
    (size : ∀ i, (univ.filter fun x => i ∈ A x).card = k) (T : Finset I) :
    (∑ x, (A x ∩ T).card) = T.card * k := by
  rw [count]; simp [size]

omit [DecidableEq X] in
theorem gram_row (hv : Fintype.card X = 45*s) (A : X → Finset I)
    (size : ∀ i, (univ.filter fun x => i ∈ A x).card = 25*s) (x : X) :
    ∑ y, gram (bit A) x y = den s (A x).card := by
    simp only [common, sum_sub_distrib, ← Nat.cast_sum, sum_const,card_univ,hv,nsmul_eq_mul]
    simp_rw [inter_comm (A x)]
    rw [intersections A _ size]
    unfold den
    push_cast; ring

omit [DecidableEq X] in
theorem rigidity (hs : 0 < s) (hv : Fintype.card X = 45*s)
    (hb : Fintype.card I ≤ 21) (A : X → Finset I)
    (size : ∀ i, (univ.filter fun x => i ∈ A x).card = 25*s)
    (pair : ∀ x y, 6 ≤ (A x ∩ A y).card) :
    Fintype.card I = 21 ∧ (∀ x, (A x).card = 11 ∨ (A x).card = 12) ∧
    (∀ x y, A x ≠ A y → (A x ∩ A y).card = 6) := by
  let D (x : X) := den s (A x).card
  have row (x) : ∑ y, gram (bit A) x y = D x := by
    exact gram_row hv A size x
  have nn (x y) : 0 ≤ gram (bit A) x y := by
    rw [common,sub_nonneg]; exact_mod_cast pair x y
  have deg (x) : 11 ≤ (A x).card := by
    have h := sum_nonneg (s := univ) fun y _ => nn x y
    rw [row] at h
    unfold D den at h
    by_contra! l
    have m : ((A x).card : ℚ) ≤ 10 := by exact_mod_cast (show (A x).card ≤ 10 by omega)
    exact (not_lt.mpr h) (mul_neg_of_pos_of_neg (by exact_mod_cast hs) (by linarith))
  have hd (x) : 0 < D x := (minorant hs _ (deg x)).1
  obtain ⟨ub,eq⟩ := sharp_trace D (bit A) hd row nn
  have t : ∑ x, (A x).card = Fintype.card I * (25*s) := by
    simpa using intersections A _ size univ
  have lower (x) (_ : x ∈ univ) :
      49 - 4*((A x).card:ℚ) ≤ 5*s*(gram (bit A) x x / D x) := by
    rw [common,inter_self]; exact (minorant hs _ (deg x)).2.1
  have tot : (∑ x, (49 - 4*((A x).card:ℚ))) = 49*(45*(s:ℚ))-4*(Fintype.card I*(25*s:ℚ)) := by
    rw [sum_sub_distrib, sum_const, card_univ,hv, ← mul_sum, ← Nat.cast_sum,t,nsmul_eq_mul]
    push_cast; ring
  have lb := sum_le_sum lower
  rw [tot,← mul_sum] at lb
  have sp : (0:ℚ) < s := by exact_mod_cast hs
  have prod := mul_le_mul_of_nonneg_left ub sp.le
  have be : Fintype.card I = 21 := by
    by_contra! no
    have l : (Fintype.card I:ℚ) < 21 := by exact_mod_cast (show Fintype.card I < 21 by omega)
    linarith only [lb,prod,mul_lt_mul_of_pos_left l sp]
  rw [be,Nat.cast_ofNat] at lb ub
  have te : (∑ x, gram (bit A) x x / D x) = (Fintype.card I:ℚ) := by
    rw [be,Nat.cast_ofNat]
    apply le_antisymm ub
    apply le_of_mul_le_mul_left _ sp
    linarith only [lb]
  refine ⟨be,?_,?_⟩
  · intro x
    have e := (sum_eq_sum_iff_of_le lower).mp (by
      rw [tot,← mul_sum,te,be]; push_cast; ring) x (mem_univ _)
    rw [common,inter_self] at e
    exact (minorant hs _ (deg x)).2.2 e
  intro x y ne
  apply le_antisymm _ (pair _ _)
  by_contra! gt
  have pos : 0 < gram (bit A) x y := by
    rw [common,sub_pos]; exact_mod_cast gt
  apply ne
  ext i
  have e := eq te i x y pos
  unfold bit at e
  split_ifs at e with a b c
  · simp [a,b]
  · simp [(hd x).ne'] at e
  · simp [(hd y).ne] at e
  · simp [a,c]
end Infinite
