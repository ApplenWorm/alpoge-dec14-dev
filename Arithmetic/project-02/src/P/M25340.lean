import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w765749 : w167285 := by
  intro hC hD k F _ _ _ _ X hg Q o y d a a' A hS hB m m' s hs
  set E : v211053 k F := .single o m + .single y m' with w730890
  set E' : v211053 k F := .single o (m + 1) + .single y (m' + 2) with w656409
  have w004449 : ∀ P, E' P = E P + (if o = P then 1 else 0) + (if y = P then 2 else 0) := by
    intro P
    simp only [w730890, w656409, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hif : ∀ P, (0 : ℤ) ≤ if o = P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have w001870 : ∀ P, (0 : ℤ) ≤ if y = P then 2 else 0 := fun P => by split_ifs <;> norm_num
  have hmono : w169090 k E ≤ w169090 k E' := w916034 hC.w335429 (Finsupp.le_def.2 fun P => by
    have := w004449 P; have := hif P; have := w001870 P; omega)
  have w197245 : ∀ u ∈ w169090 k E, a u ∈ w169090 k E' := by
    intro u hu
    rw [hC.w335429] at hu ⊢
    intro P
    have hz := P.w768506 hC.w477299
    obtain ⟨h1, h2, -⟩ := (hD k F X P P.v901826 hz).1 d a hS.1
    have w203611 := w004449 P
    by_cases w595624 : P = y
    · have hay : P.v494659 (-1) (a P.v901826) := by
        rw [w595624]; exact Or.inr (by rw [hS.2.1])
      have hg1 := h1 (-1) (by norm_num) hay _ u (hu P)
      rw [if_pos w595624.symm] at w203611
      have := hif P
      exact P.w826404 (by omega) hg1
    · have w883883 : y ≠ P := fun h => w595624 h.symm
      have ha0 : P.v494659 0 (a P.v901826) := hS.2.2 P w595624
      rw [if_neg w883883] at w203611
      by_cases w430147 : o = P
      · have := h1 0 (by norm_num) ha0 _ u (hu P)
        rw [if_pos w430147] at w203611
        exact P.w826404 (by omega) this
      · have w076856 : E P = 0 := by simp [w730890, w430147, w883883]
        rw [if_neg w430147, w076856] at w203611
        have hu0 := hu P
        rw [w076856, neg_zero] at hu0
        rw [w203611, add_zero, add_zero, neg_zero]
        exact h2 ha0 u hu0
  refine w866021 (p := fun s => ∃ s' ∈ box (w169090 k E') (w169090 k E'), Q.ι s' = A (Q.ι s)) ?_ ?_ hs
  · intro u hu q hq
    refine ⟨a u ⊗ₜ[k] q + u ⊗ₜ[k] a q,
      Submodule.add_mem _ (w343672 (w197245 u hu) (hmono hq)) (w343672 (hmono hu) (w197245 q hq)), ?_⟩
    rw [map_add, v398232.w457691, v398232.w457691, v398232.w457691, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hB.1, hB.2.1, hB.2.2]
    ring
  · rintro s t ⟨s', hs', e1⟩ ⟨t', ht', e2⟩
    exact ⟨s' + t', Submodule.add_mem _ hs' ht', by rw [map_add, map_add, map_add, e1, e2]⟩

end w439130.w902588.v878938
