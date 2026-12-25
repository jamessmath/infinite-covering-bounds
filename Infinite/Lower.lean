import Infinite.Moments
open Finset
namespace Infinite

/-- The four-covering bound for an arbitrary finite point type. -/
theorem lower_general (s : ℕ) (hs : 0 < s) (X : Type) [Fintype X]
    (hv : Fintype.card X = 45*s) (b : ℕ) (B : Fin b → Finset X)
    (h : Covers (25*s) 4 B) : 22 ≤ b := by
  classical
  by_contra! hb
  have size (i) : (univ.filter fun x => i ∈ sig B x).card = 25*s := by
    simp [sig,h.1]
  obtain ⟨bi,_,meet,_,ng,_⟩ := groups hs hv
    (show Fintype.card (Fin b) ≤ 21 by rw [Fintype.card_fin]; omega)
    (sig B) size (six hs hv B h)
  apply obstruction bi _ ng (fun _ ht => (mem_filter.mp ht).2)
    (fun _ ht _ hu => meet _ (mem_filter.mp ht).1 _ (mem_filter.mp hu).1)
  intro S sub sc
  have rep (T : S) : ∃ x, sig B x = T.val := by
    obtain ⟨x,_,e⟩ := mem_image.mp (mem_filter.mp (sub T.property)).1
    exact ⟨x,e⟩
  choose f hf using rep
  obtain ⟨U,su,i,hi⟩ := extend (subset_univ (univ.image f))
    (t := 4) (card_image_le.trans (by simp [sc]))
    (by rw [card_univ,hv]; omega) (P := fun U => ∃ i, U ⊆ B i) (fun U _ => h.2 U)
  refine ⟨i,fun T ht => ?_⟩
  have hx := hi (su (mem_image_of_mem f (mem_univ (⟨T,ht⟩ : S))))
  change i ∈ (⟨T,ht⟩ : S).val
  rw [← hf]; simp [sig,hx]

/-- The infinite family on the standard universe. -/
theorem lower (s : ℕ) (hs : 0 < s) (b : ℕ)
    (B : Fin b → Finset (Fin (45*s)))
    (h : Covers (25*s) 4 B) : 22 ≤ b :=
  lower_general s hs _ (Fintype.card_fin _) b B h

end Infinite
