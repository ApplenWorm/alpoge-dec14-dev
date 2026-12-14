module
public import P.M40460
public import P.M61191

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

theorem w780485 {F κ : Type} [Field F] [NumberField F] [Finite κ] (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) :
    logHeight (fun o : Option κ => o.elim 1 fun i => P i / P i₀) = logHeight P := by
  have := Fintype.ofFinite κ
  set Q : Option κ → F := fun o => o.elim (P i₀) P
  have w239453 : (P i₀)⁻¹ • Q = fun o : Option κ => o.elim 1 fun i => P i / P i₀ := by
    funext o
    cases o with
    | none => simp [Q, hP₀]
    | some i => simp [Q, div_eq_inv_mul]
  rw [← w239453, logHeight_smul_eq_logHeight Q (inv_ne_zero hP₀)]
  apply le_antisymm
  · convert logHeight_comp_le (fun o : Option κ => o.elim i₀ id) P using 2
    funext o
    cases o <;> rfl
  · exact logHeight_comp_le some Q

theorem w299193 {F κ : Type} [Field F] [NumberField F] [Finite κ]
    {L S : ℕ} (A : Fin (L + 1) → MvPolynomial κ ℤ) (hA : ∀ j, v992012 S (A j)) (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) (y : F) (hlead : aeval (fun i => P i / P i₀) (A (Fin.last L)) ≠ 0)
    (hy : ∑ j, aeval (fun i => P i / P i₀) (A j) * y ^ (j : ℕ) = 0) :
    logHeight₁ y ≤
      finrank ℚ F * Real.log (L + 1) + S * logHeight P + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have w432456 :=
    w439130.V.w159965.w043190 (fun j => aeval (fun i => P i / P i₀) (A j)) hlead y hy
  have w107972 := w240140 A hA (fun i => P i / P i₀)
  rw [w780485 P i₀ hP₀] at w107972
  rw [hcard] at w432456
  linarith

end w387988.w607049.w782690
