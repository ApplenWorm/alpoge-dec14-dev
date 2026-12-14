module
public import P.M26425
public import P.M34960
public import P.M27954

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry w596018

attribute [-instance] w596018.v398430

private lemma w792339 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) (c : R) (u : M) :
    c • exteriorPower.ιMulti R n (fun _ : Fin n => u) =
      exteriorPower.ιMulti R n (fun _ : Fin n => c • u) := by
  subst hn
  apply (exteriorPower.oneEquiv R M).injective
  simp [exteriorPower.oneEquiv_ιMulti]

private lemma w065840 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) {u : M} (hu : u ≠ 0) :
    exteriorPower.ιMulti R n (fun _ : Fin n => u) ≠ 0 := by
  subst hn
  intro h
  apply hu
  simpa [exteriorPower.oneEquiv_ιMulti] using congrArg (exteriorPower.oneEquiv R M) h

theorem w619911 : w682927 := by
  intro F _ _ P s x hs hx
  have w846707 : (w144015 : w481650.K) ≠ 0 := w370215
  have hD : KaehlerDifferential.D ℚ w481650.K w144015 ≠ 0 :=
    w758414
  have w038255 : (w144015 : w481650.K) - 1 ≠ 0 := by
    intro h
    apply hD
    rw [sub_eq_zero.mp h]
    exact Derivation.map_one_eq_zero _
  have w107972 : ∀ i, (![1, x] : Fin 2 → F) i =
      P.iso ((w481650.X.residue P.pt).hom
        ((![1, s] : Fin 2 → w481650.X.presheaf.stalk P.pt) i)) := by
    intro i
    fin_cases i
    · simp
    · simp [hx]
  have hunit : ∃ i, IsUnit ((![1, s] : Fin 2 → w481650.X.presheaf.stalk P.pt) i) :=
    ⟨0, by simp⟩
  constructor
  · have hc : ∀ i : Fin 2, w793116 i =
        algebraMap (w481650.X.presheaf.stalk P.pt) w481650.K
          ((![1, s] : Fin 2 → w481650.X.presheaf.stalk P.pt) i) •
            (1 : w481650.K) := by
      intro i
      fin_cases i
      · simp only [w793116, Fin.zero_eta, Matrix.cons_val_zero, map_one, one_smul]
        rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          mul_one]
        rw [hs]
        rfl
    exact ⟨1, ![1, s], one_ne_zero, hc, hunit, w107972⟩
  · have hw : w463685 0 ≠ 0 := by
      simp only [w463685, Matrix.cons_val_zero]
      exact w065840 rfl (smul_ne_zero (inv_ne_zero (mul_ne_zero w846707 w038255)) hD)
    refine ⟨w463685 0, ![1, s], hw, ?_, hunit, w107972⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hs]
      simp only [w463685, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [w792339 (n := w481650.dim) rfl, smul_smul]
      congr 3
      field_simp

end w439130.V.w052580
