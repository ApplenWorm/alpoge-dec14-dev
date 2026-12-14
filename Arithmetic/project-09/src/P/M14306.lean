module
public import P.M81607

@[expose] public section

namespace w439130.V.w159965

open MvPolynomial w351061

variable (k : ℕ)

noncomputable def w221017 : Fin (k + 2) → MvPolynomial (Fin k) ℚ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin k) ℚ) 1
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℚ) X (-(1 + ∑ i, X i)))

@[simp] theorem w765475 : w221017 k 0 = 1 := by
  simp [w221017]

@[simp] theorem w510092 (i : Fin k) : w221017 k i.castSucc.succ = X i := by
  simp [w221017]

@[simp] theorem w989959 : w221017 k (Fin.last (k + 1)) = -(1 + ∑ i, X i) := by
  rw [← Fin.succ_last]
  simp [w221017]

theorem w053215 : ∑ i, w221017 k i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, w765475, w510092, w989959]
  ring

theorem w074320 (i : Fin (k + 2)) : w221017 k i ≠ 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, w989959]
      intro h
      have := congrArg (eval (0 : Fin k → ℚ)) h
      simp at this
    | cast i => rw [w510092]; exact X_ne_zero i

noncomputable def w348401 (i : Fin (k + 2)) : w747048 k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) (w221017 k i)

theorem w044324 (i : Fin (k + 2)) : w348401 k i ≠ 0 := by
  rw [w348401, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact w074320 k i

theorem w337045 : ∑ i, w348401 k i = 0 := by
  simp only [w348401, ← map_sum, w053215, map_zero]

theorem w796612 (p : MvPolynomial (Fin k) ℚ) :
    algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) p ∈
      IntermediateField.adjoin ℚ (Set.range (w348401 k)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i.castSucc.succ, ?_⟩)
    simp [w348401]

theorem w321898 : IntermediateField.adjoin ℚ (Set.range (w348401 k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) z
  exact div_mem (w796612 k p) (w796612 k q)

noncomputable def w373006 : MvPolynomial (Fin (k + 2)) ℤ := ∏ i, X i

theorem w374087 : (w373006 k).IsHomogeneous (k + 2) := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) (fun i => (X i : MvPolynomial (Fin (k + 2)) ℤ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)
  simpa [w373006] using this

noncomputable def w018343 : Pair where
  K := w747048 k
  M := k + 1
  x := w348401 k
  x_zero := by simp [w348401]
  x_ne := w044324 k
  w501751 := w321898 k
  n := k
  w107538 := w196163 k
  r := 1
  g := fun _ => w373006 k
  deg := fun _ => k + 2
  homogeneous := fun _ => w374087 k
  proper := ⟨0, by
    simp only [w373006, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun i _ => w044324 k i⟩

end w439130.V.w159965
