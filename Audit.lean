import Infinite

#print Infinite.Covers
#print Infinite.sig
#check @Infinite.lower
#check @Infinite.lower_general
#check @Infinite.pair_lower

-- Check both results independently of the project definitions.
example (s : ℕ) (hs : 0 < s) (b : ℕ) (B : Fin b → Finset (Fin (45*s)))
    (sz : ∀ i, (B i).card = 25*s)
    (cover : ∀ S : Finset (Fin (45*s)), S.card = 4 → ∃ i, S ⊆ B i) : 22 ≤ b :=
  Infinite.lower s hs b B ⟨sz,cover⟩

example (s : ℕ) (hs : 0 < s) (b : ℕ) (B : Fin b → Finset (Fin (45*s)))
    (sz : ∀ i, (B i).card = 25*s)
    (pairs : ∀ x y, x ≠ y →
      6 ≤ (Finset.univ.filter fun i => x ∈ B i ∧ y ∈ B i).card) : 22 ≤ b := by
  apply Infinite.pair_lower s hs _ (Fintype.card_fin _) b B sz
  intro x y h
  have e : Infinite.sig B x ∩ Infinite.sig B y =
      Finset.univ.filter fun i => x ∈ B i ∧ y ∈ B i := by
    ext; simp [Infinite.sig]
  rw [e]; exact pairs x y h

#print axioms Infinite.Covers
#print axioms Infinite.count
#print axioms Infinite.extend
#print axioms Infinite.det_constant
#print axioms Infinite.nonsquare
#print axioms Infinite.quotient_impossible
#print axioms Infinite.pair_lower
#print axioms Infinite.five
#print axioms Infinite.fiber
#print axioms Infinite.groups
#print axioms Infinite.sig
#print axioms Infinite.six
#print axioms Infinite.bit
#print axioms Infinite.common
#print axioms Infinite.den
#print axioms Infinite.minorant
#print axioms Infinite.intersections
#print axioms Infinite.gram_row
#print axioms Infinite.rigidity
#print axioms Infinite.lower_general
#print axioms Infinite.lower
#print axioms Infinite.moments
#print axioms Infinite.obstruction
#print axioms Infinite.Q
#print axioms Infinite.projection
#print axioms Infinite.ip
#print axioms Infinite.ip_symm
#print axioms Infinite.ip_nn
#print axioms Infinite.proj
#print axioms Infinite.ip_proj
#print axioms Infinite.proj_norm
#print axioms Infinite.energy
#print axioms Infinite.mass
#print axioms Infinite.pivot
#print axioms Infinite.mass_bound
#print axioms Infinite.gram
#print axioms Infinite.sharp_trace
