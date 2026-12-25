import Infinite.Groups
open Finset
namespace Infinite

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Double-count ordered incidences, including diagonal pairs in the second moment. -/
theorem moments (bi : Fintype.card I = 21) (G : Finset (Finset I)) (ng : G.card = 6)
    (deg : ∀ T ∈ G, T.card = 12)
    (meet : ∀ T ∈ G, ∀ U ∈ G, T ≠ U → (T ∩ U).card = 6) :
    let h := fun i => (G.filter fun T => i ∈ T).card
    (∀ i, h i = 3 ∨ h i = 4) ∧ (univ.filter fun i => h i = 4).card = 9 := by
  let h := fun i => (G.filter fun T => i ∈ T).card
  have first : ∑ i, h i = 72 := by
    have l := count G univ id
    simp only [id_eq, inter_univ] at l
    rw [sum_congr rfl deg] at l
    simpa [ng,h] using l.symm
  have localSum (T) (ht : T ∈ G) : ∑ i ∈ T, h i = 42 := by
    have l := count G T id
    simp only [id_eq] at l
    have e (U) (hu : U ∈ G) : (U ∩ T).card = 6 + if U = T then 6 else 0 := by
      split
      · subst U; rw [inter_self,deg T ht]
      · rename_i ne; exact meet U hu T ht ne
    rw [sum_congr rfl e] at l
    simpa [sum_add_distrib,ng,ht,h] using l.symm
  have second : ∑ i, h i * h i = 252 := by
    have l := sum_congr rfl localSum
    rw [sum_const,smul_eq_mul,ng] at l
    have e (T : Finset I) : ∑ i ∈ T, h i = ∑ i, if i ∈ T then h i else 0 := by
      rw [← sum_filter]; simp
    simp_rw [e] at l
    rw [sum_comm] at l
    simp only [← sum_filter,sum_const,smul_eq_mul] at l
    exact l
  have point (i) : 7*h i ≤ h i*h i + 12 := by
    by_cases l : h i ≤ 3
    · nlinarith [Nat.mul_le_mul_left (h i) l]
    · have : 4 ≤ h i := by omega
      nlinarith
  have eq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => point i)).mp (by
    rw [← mul_sum,first,sum_add_distrib,second,sum_const,card_univ,bi]; rfl)
  have both (i) : h i = 3 ∨ h i = 4 := by
    have z := eq i (mem_univ i)
    by_contra! no
    rcases (show h i ≤ 2 ∨ 5 ≤ h i by omega) with l|l
    · nlinarith
    · nlinarith
  have e (i) : h i = 3 + if h i = 4 then 1 else 0 := by
    have := both i; split <;> omega
  rw [sum_congr (rfl : (univ : Finset I) = univ) (fun i _ => e i),sum_add_distrib,
    sum_const,card_univ,bi,smul_eq_mul,sum_boole,Nat.cast_id] at first
  exact ⟨both,by change (univ.filter fun i => h i = 4).card = 9; omega⟩

/-- Every required four-set would have to be one of only nine images. -/
theorem obstruction (bi : Fintype.card I = 21) (G : Finset (Finset I)) (ng : G.card = 6)
    (deg : ∀ T ∈ G, T.card = 12)
    (meet : ∀ T ∈ G, ∀ U ∈ G, T ≠ U → (T ∩ U).card = 6)
    (cov : ∀ S ⊆ G, S.card = 4 → ∃ i, ∀ T ∈ S, i ∈ T) : False := by
  let F (i : I) := G.filter fun T => i ∈ T
  obtain ⟨both,nine⟩ := moments bi G ng deg meet
  have sub : G.powersetCard 4 ⊆ (univ.filter fun i => (F i).card = 4).image F := by
    intro S hs
    obtain ⟨u,v⟩ := mem_powersetCard.mp hs
    obtain ⟨i,hi⟩ := cov S u v
    have l : S ⊆ F i := fun T ht => mem_filter.mpr ⟨u ht,hi _ ht⟩
    have a : (F i).card = 3 ∨ (F i).card = 4 := both i
    have := card_le_card l
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,
      (eq_of_subset_of_card_le l (by omega)).symm⟩
  have l := (card_le_card sub).trans card_image_le
  rw [card_powersetCard,ng] at l
  exact (show ¬ Nat.choose 6 4 ≤ 9 by decide) (l.trans nine.le)
end Infinite
