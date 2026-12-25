import Infinite.Incidence
open Finset
namespace Infinite

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {s : ℕ}

def fiber (A : X → Finset I) (T : Finset I) := univ.filter fun x => A x = T

/-- Count each signature fibre, then count the fibres of each size. -/
theorem groups (hs : 0 < s) (hv : Fintype.card X = 45*s)
    (hb : Fintype.card I ≤ 21) (A : X → Finset I)
    (size : ∀ i, (univ.filter fun x => i ∈ A x).card = 25*s)
    (pair : ∀ x y, 6 ≤ (A x ∩ A y).card) :
    let G := univ.image A
    Fintype.card I = 21 ∧
    (∀ T ∈ G, (T.card = 11 ∧ (fiber A T).card = s) ∨
               (T.card = 12 ∧ (fiber A T).card = 5*s)) ∧
    (∀ T ∈ G, ∀ U ∈ G, T ≠ U → (T ∩ U).card = 6) ∧
    (G.filter fun T => T.card = 11).card = 15 ∧
    (G.filter fun T => T.card = 12).card = 6 ∧ G.card = 21 ∧
    (univ.filter fun x => (A x).card = 11).card = 15*s ∧
    (univ.filter fun x => (A x).card = 12).card = 30*s := by
  obtain ⟨bi,deg,diff⟩ := rigidity hs hv hb A size pair
  let G := univ.image A
  have mult (T) (hT : T ∈ G) : (T.card = 11 ∧ (fiber A T).card = s) ∨
      (T.card = 12 ∧ (fiber A T).card = 5*s) := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hT
    have aux (y) : (A y ∩ A x).card =
        6 + (if A y = A x then 1 else 0 : ℕ) * ((A x).card-6) := by
      split
      · rename_i e; rw [e,inter_self]; have := deg x; omega
      · rename_i e; rw [diff _ _ e]; simp
    have h := intersections A _ size (A x)
    simp only [aux,sum_add_distrib,sum_const,card_univ,hv,smul_eq_mul,← sum_mul,
      sum_boole,Nat.cast_id] at h
    unfold fiber
    rcases deg x with e|e <;> rw [e] at h <;> omega
  have meet (T) (hT : T ∈ G) (U) (hU : U ∈ G) (ne : T ≠ U) :
      (T ∩ U).card = 6 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hT
    obtain ⟨y,_,rfl⟩ := mem_image.mp hU
    exact diff x y ne
  have total := intersections A _ size univ
  simp only [inter_univ,card_univ,bi] at total
  have n (d : ℕ) (h : d = 11 ∨ d = 12) :
      (univ.filter fun x => (A x).card = d).card = (if d = 11 then 15*s else 30*s) := by
    rcases h with rfl|rfl
    · have e (x) : (A x).card + (if (A x).card = 11 then 1 else 0 : ℕ) = 12 := by
        have := deg x; split <;> omega
      have l := sum_congr (rfl : (univ : Finset X) = univ) fun x _ => e x
      simp only [sum_add_distrib,total,sum_boole,Nat.cast_id,sum_const,card_univ,hv,smul_eq_mul] at l
      simp; omega
    · have e (x) : (A x).card = 11 + (if (A x).card = 12 then 1 else 0 : ℕ) := by
        have := deg x; split <;> omega
      rw [sum_congr (rfl : (univ : Finset X) = univ) (fun x _ => e x)] at total
      simp only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,card_univ,hv,smul_eq_mul] at total
      simp; omega
  have f (d : ℕ) : ∑ T ∈ G.filter (fun T => T.card = d), (fiber A T).card =
      (univ.filter fun x => (A x).card = d).card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter]
    simp [G]
  have g11 := (f 11).trans (n 11 (.inl rfl))
  have g12 := (f 12).trans (n 12 (.inr rfl))
  have a : (G.filter fun T => T.card = 11).card = 15 := by
    rw [sum_congr rfl (g := fun _ => s) (fun T ht => by
      obtain ⟨u,v⟩ := mem_filter.mp ht; have := mult T u; dsimp; omega),sum_const,smul_eq_mul] at g11
    exact Nat.eq_of_mul_eq_mul_right hs g11
  have b : (G.filter fun T => T.card = 12).card = 6 := by
    rw [sum_congr rfl (g := fun _ => 5*s) (fun T ht => by
      obtain ⟨u,v⟩ := mem_filter.mp ht; have := mult T u; dsimp; omega),sum_const,smul_eq_mul,← mul_assoc] at g12
    have := Nat.eq_of_mul_eq_mul_right hs (show _ = 30*s from g12)
    omega
  have c : G.card = 21 := by
    have e (T) (ht : T ∈ G) : (if T.card = 11 then 1 else 0 : ℕ) +
        (if T.card = 12 then 1 else 0 : ℕ) = 1 := by
      have := mult T ht; split_ifs <;> omega
    have l := sum_congr rfl e
    simpa [sum_add_distrib,sum_boole,a,b] using l.symm
  exact ⟨bi,mult,meet,a,b,c,n 11 (.inl rfl),n 12 (.inr rfl)⟩
end Infinite
