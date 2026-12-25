import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Powerset
open Finset
namespace Infinite

/-- The index distinguishes blocks even when their underlying sets agree. -/
def Covers {α : Type} {b : ℕ} (k t : ℕ) (B : Fin b → Finset α) : Prop :=
  (∀ i, (B i).card = k) ∧ ∀ S : Finset α, S.card = t → ∃ i, S ⊆ B i

variable {α β : Type} [DecidableEq β]

/-- Count incidences between two finite sets by points and by coordinates. -/
theorem count (U : Finset α) (T : Finset β) (A : α → Finset β) :
    ∑ x ∈ U, (A x ∩ T).card = ∑ j ∈ T, (U.filter fun x => j ∈ A x).card := by
  have e (x : α) : A x ∩ T = T.filter fun j => j ∈ A x := by ext; simp [and_comm]
  have aux {γ : Type} (s : Finset γ) (p : γ → Prop) [DecidablePred p] : (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by simp [sum_boole]
  simp_rw [e, aux]
  rw [sum_comm]

theorem extend {U S : Finset α} {t : ℕ} (h : S ⊆ U) (hl : S.card ≤ t)
    (hu : t ≤ U.card) {P : Finset α → Prop} (hc : ∀ T ⊆ U, T.card = t → P T) :
    ∃ T, S ⊆ T ∧ P T := by
  obtain ⟨T,a,b,c⟩ := exists_subsuperset_card_eq h hl hu
  exact ⟨T,a,hc T b c⟩
end Infinite
