import Infinite.Basic
open Finset
namespace Infinite

variable {X I : Type} [DecidableEq X] [DecidableEq I]

/-- At most five coordinates cannot support intersecting signatures of uniform coordinate frequency k on more than 9k/5 points. -/
theorem five (U : Finset X) (T : Finset I) (A : X → Finset I) (k : ℕ)
    (ht : T.card ≤ 5) (hr : 9*k < 5*U.card)
    (sub : ∀ x ∈ U, A x ⊆ T)
    (size : ∀ i ∈ T, (U.filter fun x => i ∈ A x).card = k)
    (hit : ∀ x ∈ U, ∀ y ∈ U, ∃ i ∈ A x, i ∈ A y) : False := by
  let C (i : I) := U.filter fun x => i ∈ A x
  have deg (x) (hx : x ∈ U) : 2 ≤ (A x).card := by
    by_contra! h
    obtain ⟨a,ha,_⟩ := hit x hx x hx
    have hsub : U ⊆ C a := by
      intro y hy
      obtain ⟨i,hi,hi'⟩ := hit x hx y hy
      rw [card_le_one.mp (by omega : (A x).card ≤ 1) _ hi _ ha] at hi'
      exact mem_filter.mpr ⟨hy,hi'⟩
    have := card_le_card hsub
    unfold C at this
    rw [size a (sub x hx ha)] at this
    omega
  let E (a b : I) := ∃ x ∈ U, A x = {a,b}
  have swap {a b} (e : E a b) : E b a := by simpa [E, pair_comm b a] using e
  have edge {a b} (e : E a b) :
      a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ ∀ y ∈ U, a ∈ A y ∨ b ∈ A y := by
    obtain ⟨x,hx,he⟩ := e
    have h := sub x hx
    have d := deg x hx
    rw [he] at h d
    refine ⟨h (by simp), h (by simp), ?_, ?_⟩
    · rintro rfl; simp at d
    intro y hy
    obtain ⟨i,hi,hi'⟩ := hit x hx y hy
    rw [he, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> tauto
  -- An edge forces its two blocks to cover the universe.
  have cap {a b} (e : E a b) : U.card + (C a ∩ C b).card = 2*k := by
    obtain ⟨ha,hb,_,h⟩ := edge e
    have u : C a ∪ C b = U := by
      ext y
      simp only [C, mem_union, mem_filter]
      specialize h y
      tauto
    have z := card_union_add_card_inter (C a) (C b)
    rw [u] at z
    change _ = (C a).card + (C b).card at z
    have sa : (C a).card = k := size _ ha
    have sb : (C b).card = k := size _ hb
    omega
  -- A triangle would cover the universe by three small pair intersections.
  have tri {a b c} (ab : E a b) (ac : E a c) (bc : E b c) : False := by
    have z : U ⊆ (C a ∩ C b) ∪ (C a ∩ C c) ∪ (C b ∩ C c) := by
      intro x hx
      have := (edge ab).2.2.2 x hx
      have h := (edge ac).2.2.2 x hx
      have g := (edge bc).2.2.2 x hx
      simp only [C, mem_union, mem_inter, mem_filter]
      tauto
    have l := (card_le_card z).trans (card_union_le _ _)
    have m := card_union_le (C a ∩ C b) (C a ∩ C c)
    have := cap ab
    have := cap ac
    have := cap bc
    omega
  -- Three leaves force every centre point into an intersection with an active leaf. There are at most four active leaves.
  have star {a b c d} (ab : E a b) (ac : E a c) (ad : E a d)
      (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
    let L := T.filter fun i => E a i
    have cover : C a ⊆ L.biUnion fun i => C a ∩ C i := by
      intro x hx
      obtain ⟨hu,ha⟩ := mem_filter.mp hx
      suffices ∃ i ∈ A x, E a i by
        obtain ⟨i,hi,e⟩ := this
        exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨sub _ hu hi,e⟩,mem_inter.mpr
          ⟨hx,mem_filter.mpr ⟨hu,hi⟩⟩⟩
      by_contra! hn
      have l : A x ∪ {b,c,d} ⊆ T := union_subset (sub _ hu)
        (insert_subset (edge ab).2.1 (insert_subset (edge ac).2.1 (singleton_subset_iff.mpr (edge ad).2.1)))
      have e : A x ∩ {b,c,d} = ∅ := by
        ext i
        simp
        intro hi; refine ⟨?_,?_,?_⟩ <;> rintro rfl
        · exact hn _ hi ab
        · exact hn _ hi ac
        · exact hn _ hi ad
      have t := card_union_add_card_inter (A x) {b,c,d}
      rw [e,card_empty, show ( {b,c,d} : Finset I).card = 3 by simp [bc,bd,cd]] at t
      have := card_le_card l
      obtain ⟨i,hi,ne⟩ := exists_mem_ne (show 1 < (A x).card from deg _ hu) a
      exact hn i hi ⟨x,hu,(eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hi) : ({a,i} : Finset I) ⊆ A x)
        (by rw [card_pair ne.symm]; omega)).symm⟩
    have n : L.card ≤ 4 := by
      have s : L ⊆ T.erase a := fun i hi => mem_erase.mpr
        ⟨(edge (mem_filter.mp hi).2).2.2.1.symm,(mem_filter.mp hi).1⟩
      have := card_le_card s
      rw [card_erase_of_mem (edge ab).1] at this
      omega
    have u := (card_le_card cover).trans card_biUnion_le
    have v := sum_le_sum (s := L) fun i hi =>
      (show (C a ∩ C i).card ≤ 2*k-U.card by have := cap (mem_filter.mp hi).2; omega)
    rw [sum_const,smul_eq_mul] at v
    have := Nat.mul_le_mul_right (2*k-U.card) n
    have sa : (C a).card = k := size _ (edge ab).1
    have := cap ab
    omega
  -- Even after two pair intersections are discarded, some signature has degree two.
  have many (S : Finset X) (hs : S.card ≤ 2*(2*k-U.card)) :
      ∃ x ∈ U, x ∉ S ∧ (A x).card = 2 := by
    apply Classical.byContradiction; intro hn
    have l := sum_le_sum (s := U) fun x hx =>
      (show 3 ≤ (A x ∩ T).card + (if x ∈ S then 1 else 0 : ℕ) by
        rw [inter_eq_left.mpr (sub _ hx)]
        have := deg x hx
        by_cases q : x ∈ S
        · rw [if_pos q]; omega
        · rw [if_neg q]; have : (A x).card ≠ 2 := fun e => hn ⟨x,hx,q,e⟩; omega)
    rw [sum_const,smul_eq_mul,sum_add_distrib,count,sum_boole] at l
    rw [sum_congr rfl size,sum_const,smul_eq_mul] at l
    simp only [Nat.cast_id] at l
    have := card_le_card (show (U.filter fun x => x ∈ S) ⊆ S from
      fun x hx => (mem_filter.mp hx).2)
    have := Nat.mul_le_mul_right k ht
    omega
  -- Choose two more edges. The third closes a triangle or creates a three-leaf star.
  have nextEdge {a b} (ab : E a b) : False := by
    obtain ⟨x,hx,hout,dx⟩ := many (C a ∩ C b) (by have := cap ab; omega)
    have step {i j} (ij : E i j) (hi : i ∈ A x) (hj : j ∉ A x) : False := by
      obtain ⟨c,hc,ne⟩ := exists_mem_ne (show 1 < (A x).card by omega) i
      have ex : A x = {i,c} := (eq_of_subset_of_card_le
        (insert_subset hi (singleton_subset_iff.mpr hc))
        (by rw [card_pair ne.symm,dx])).symm
      have ic : E i c := ⟨x,hx,ex⟩
      obtain ⟨y,hy,out,dy⟩ := many ((C i ∩ C j) ∪ (C i ∩ C c))
        ((card_union_le _ _).trans (by have := cap ij; have := cap ic; omega))
      simp only [C,mem_union,mem_inter,mem_filter,hy,true_and] at out
      have jc : j ≠ c := by rintro rfl; contradiction
      by_cases h : i ∈ A y
      · obtain ⟨d,hd,nd⟩ := exists_mem_ne (show 1 < (A y).card by omega) i
        have id' : E i d := ⟨y,hy,(eq_of_subset_of_card_le
          (insert_subset h (singleton_subset_iff.mpr hd))
          (by rw [card_pair nd.symm,dy])).symm⟩
        exact star ij ic id' jc (by rintro rfl; tauto) (by rintro rfl; tauto)
      have u := ((edge ij).2.2.2 y hy).resolve_left h
      have v := ((edge ic).2.2.2 y hy).resolve_left h
      exact tri ij ic ⟨y,hy,(eq_of_subset_of_card_le
        (insert_subset u (singleton_subset_iff.mpr v)) (by rw [card_pair jc,dy])).symm⟩
    simp only [C,mem_inter,mem_filter,hx,true_and] at hout
    rcases (edge ab).2.2.2 x hx with ha|hb
    · exact step ab ha (by tauto)
    · exact step (swap ab) hb (by tauto)
  obtain ⟨x,hx,_,dx⟩ := many ∅ (by simp)
  obtain ⟨a,b,_,e⟩ := card_eq_two.mp dx
  exact nextEdge (a := a) (b := b) ⟨x,hx,e⟩
end Infinite
