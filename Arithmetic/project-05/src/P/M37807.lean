module
public import P.M77324

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

private theorem w535097 {K : Type*} [Field K] {h : K[X]} (hh : h.Separable)
    (a : K) : (h.comp (X + C a)).Separable := by
  have hc := IsCoprime.map hh (compRingHom (X + C a))
  unfold Separable
  rw [derivative_comp]
  simpa using hc

private theorem w734063 {h : ℂ[X]} {R : ℝ}
    (hR : ∀ w : ℂ, h.eval w = 0 → ‖w‖ < R) {a b : ℂ} (hab : 2 * R ≤ ‖a - b‖) :
    IsCoprime (h.comp (X + C a)) (h.comp (X + C b)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  by_contra hcon
  simp only [ne_eq, not_or, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [coe_aeval_eq_eval] at h1 h2
  simp only [eval_comp, eval_add, eval_X, eval_C] at h1 h2
  have hsub : a - b = (z + a) - (z + b) := by ring
  have := norm_sub_le (z + a) (z + b)
  rw [← hsub] at this
  linarith [hR _ h1, hR _ h2]

private theorem w069086 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {w : ℂ} (hw : (f.map (Int.castRingHom ℂ)).eval w = 0) :
    ‖w‖ < H + 1 := by
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with w362091
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have w767044 : h ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf
  have hlt : (‖w‖₊ : ℝ) < (cauchyBound h : ℝ) := by
    exact_mod_cast IsRoot.norm_lt_cauchyBound w767044 hw
  have hcoeff : ∀ i, ‖h.coeff i‖ ≤ H := by
    intro i
    rw [w362091, coeff_map, eq_intCast, Complex.norm_intCast]
    exact_mod_cast hH i
  have hlc : 1 ≤ ‖h.leadingCoeff‖ := by
    rw [w362091, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have hsup : ((sup (range h.natDegree) (‖h.coeff ·‖₊) : NNReal) : ℝ) ≤ H := by
    have : sup (range h.natDegree) (‖h.coeff ·‖₊) ≤ (H : NNReal) :=
      Finset.sup_le fun i _ => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_natCast]
        exact hcoeff i
    exact_mod_cast this
  have hcb : (cauchyBound h : ℝ) ≤ H + 1 := by
    rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm]
    have hpos : (0 : ℝ) < ‖h.leadingCoeff‖ := by linarith
    have : ((sup (range h.natDegree) (‖h.coeff ·‖₊) : NNReal) : ℝ) / ‖h.leadingCoeff‖ ≤ H := by
      rw [div_le_iff₀ hpos]
      nlinarith [NNReal.coe_nonneg (sup (range h.natDegree) (‖h.coeff ·‖₊))]
    linarith
  rw [← coe_nnnorm]
  linarith

theorem w495256 : w262831 := by
  intro f H J hf hH
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with w362091
  have w357405 : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = h := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hsep : h.Separable := w357405 ▸ hf.map
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hsep.ne_zero (by simp [h])
  set l := w363746 H with w109504
  have hl : 2 * ((H : ℝ) + 1) < l := by
    rw [w109504, w363746]; push_cast; linarith
  have w822889 : (w288471 f J l).map (Int.castRingHom ℂ) =
      ∏ i ∈ range J, h.comp (X + C ((i : ℂ) * l)) := by
    simp [w288471, h, Polynomial.map_prod, Polynomial.map_comp]
  rw [← separable_map (algebraMap ℚ ℂ), Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ), w822889]
  apply separable_prod'
  · intro x _ y _ hxy
    apply w734063 (R := (H : ℝ) + 1)
      (fun w hw => w069086 w029106 hH hw)
    have hxy' : (1 : ℝ) ≤ |(x : ℝ) - y| := by
      have := Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hxy : (x : ℤ) ≠ y))
      exact_mod_cast this
    have heq : (x : ℂ) * l - (y : ℂ) * l = (((x : ℝ) - y) * l : ℝ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    nlinarith
  · intro x _
    exact w535097 hsep _

end w387988.w703637
