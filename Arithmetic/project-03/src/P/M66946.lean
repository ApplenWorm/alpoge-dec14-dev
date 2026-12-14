module
public import P.M31977
public import P.M55831
public import P.M47880

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Height AdmissibleAbsValues

theorem w126308 {F : Type} [Field F] [CharZero F] {n : ℕ} {α : Fin n → F}
    (hα : LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F)) {q : ℤ} (hq : q ≠ 0) (p : ℤ)
    (i : Fin n) : (q : F) * α i - p ≠ 0 := by
  intro h
  have h2 := Fintype.linearIndependent_iff.mp hα
    (Fin.cons (-(p : ℚ)) (Pi.single i (q : ℚ))) ?_ i.succ
  · exact hq (by simpa using h2)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Rat.smul_def, Rat.cast_neg, Rat.cast_intCast,
      mul_one]
    linear_combination h

theorem w364303 {F : Type} [Field F] [NumberField F] {n : ℕ}
    (α : Fin n → F) (σ : F →+* ℝ) {q : ℤ} (hq : q ≠ 0) (i : Fin n) :
    w819823 ![(q : F) * α i - (w607825 σ α q i.succ : F)] ≤
      w819823 α + Real.log (2 * w646365 (w607825 σ α q)) := by
  set x := w607825 σ α q with hx
  set β : F := (q : F) * α i - (x i.succ : F) with hβ
  have hxB : ∀ j, |(x j : ℝ)| ≤ w646365 x := fun j ↦ Finite.le_ciSup_of_le j le_rfl
  have hx0 : x 0 = q := rfl
  have hB : 1 ≤ w646365 x := by
    have h1 : (1 : ℝ) ≤ |(x 0 : ℝ)| := by
      rw [hx0]
      exact_mod_cast Int.one_le_abs hq
    exact h1.trans (hxB 0)
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set a : Fin (1 + 1) → F := Fin.cons 1 ![β] with ha
  have hle : mulHeight a ≤ (2 * w646365 x) ^ totalWeight F * mulHeight u := by
    refine w233970 u a ![1, -x i.succ] ![0, q] ![0, 0] ![0, i.succ] (w646365 x) hB
      (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · fin_cases k
      · simpa using hB
      · simpa using hxB i.succ
    · fin_cases k
      · simpa using zero_le_one.trans hB
      · simpa [hx0] using hxB 0
    · fin_cases k
      · simp [ha, hu]
      · simp [ha, hu, hβ]
        try ring
  have hne1 : a ≠ 0 := fun h ↦ by simpa [ha] using congrFun h 0
  have hne2 : u ≠ 0 := fun h ↦ by simpa [hu] using congrFun h 0
  have e1 : w126728 a = mulHeight a := by
    rw [NumberField.mulHeight_eq hne1]
    rfl
  have e2 : w126728 u = mulHeight u := by
    rw [NumberField.mulHeight_eq hne2]
    rfl
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have w895881 : (totalWeight F : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h2B : (0 : ℝ) < 2 * w646365 x := by linarith
  have w463900 : Real.log (mulHeight a) ≤
      (Module.finrank ℚ F : ℝ) * Real.log (2 * w646365 x) + Real.log (mulHeight u) := by
    rw [← w895881, ← Real.log_pow, ← Real.log_mul (pow_pos h2B _).ne' (mulHeight_pos u).ne']
    exact Real.log_le_log (mulHeight_pos a) hle
  show Real.log (w126728 a) / (Module.finrank ℚ F : ℝ) ≤
    Real.log (w126728 u) / (Module.finrank ℚ F : ℝ) + Real.log (2 * w646365 x)
  rw [e1, e2, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem w307457 : w852242 := by
  intro F _ _ n α σ hα q hq i
  have hβ := w126308 hα hq (w607825 σ α q i.succ) i
  have hL := w777965 F (Complex.ofRealHom.comp σ) _ hβ
  have hH := w364303 α σ hq i
  have w319248 : σ ((q : F) * α i - (w607825 σ α q i.succ : F)) =
      (q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) := by
    simp [w607825]
  have hσ : ‖(Complex.ofRealHom.comp σ) ((q : F) * α i - (w607825 σ α q i.succ : F))‖ =
      w155093 (q * σ (α i)) := by
    rw [w155093, RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
      w319248]
  rw [hσ] at hL
  refine le_trans (Real.exp_le_exp.mpr ?_) hL
  have hd : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left hH hd
  linarith

end w439130.v447140.v804606
