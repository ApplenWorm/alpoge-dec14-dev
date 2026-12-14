module
public import P.M87300

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v786994
open NumberField Height Module w351061

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma w570976 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma w695033 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma w552000 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) w570976.le

private lemma w158926 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma w658758 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma w080101 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := w570976 (F := F)
  have h := logHeight₁_add_le x y
  rw [w695033] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma w677842 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma w212495 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma w120988 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma w644862 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, w158926, le_refl]
  | succ n ih =>
    push_cast
    have h := w080101 (n : F) 1
    rw [w658758] at h
    linarith

private lemma w602686 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact w644862 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, w120988]
    exact w644862 _

private lemma w080727 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := w748277 (r.num : F) (r.den : F)⁻¹
  rw [w212495] at h1
  have h2 := w602686 (F := F) r.num
  have h3 := w644862 (F := F) r.den
  linarith

end Height

theorem w872210 : w339979 := by
  refine ⟨fun F _ _ => ⟨w158926, w658758, fun x y => ⟨w552000 x, ?_, w748277 x y, w120988 x, w212495 x⟩⟩,
    fun q => ⟨(q.num.natAbs + q.den) * Real.log 2, fun F _ _ => w080727 q⟩⟩
  have h := w080101 x y
  have h2 := w677842
  linarith

end w439130.V.w564828.v786994
