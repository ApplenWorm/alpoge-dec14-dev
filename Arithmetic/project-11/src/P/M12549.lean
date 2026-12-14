import P.M25305

section

noncomputable section
namespace w403962.w820376.v625783
open Polynomial NumberField IsDedekindDomain w820376.w552837

namespace w916756

section w930170
variable {L : Type} [Field L] [NumberField L]

theorem v232594 (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    w759676.w481559 w (y * z) = w759676.w481559 w y + w759676.w481559 w z := by
  unfold w759676.w481559
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem w820033 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : w759676.v367619 w q) :
    0 < w759676.w481559 w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have w713276 : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log w713276 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold w759676.w481559
  omega

theorem w000475 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : w759676.v367619 w q) {y : L}
    (hy : y ≠ 0) :
    w759676.w397832 w q ((q : L) * y) = 1 + w759676.w397832 w q y := by
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < w759676.w481559 w (q : L) := by exact_mod_cast w820033 hq
  unfold w759676.w397832
  rw [v232594 w w190203 hy]
  push_cast
  field_simp

theorem w862373 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    w759676.w397832 w q y = 0 := by
  simp [w759676.w397832, w759676.w481559, h]

theorem w206561 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : w759676.w173320 (w759676.w397832 w q) y = 0 :=
        by
  simp [w759676.w173320, w862373 q h₀, w862373 q h₁]

theorem w314056 {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L)
    (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) :=
      not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end w930170

theorem w782809 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) :
    0 ≤ w502028 P q x₀ := by
  unfold w502028
  split_ifs
  · have h : (1 : ℝ) / (w759676.w481559 P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (w759676.w481559 P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem w542740 {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
        (neg_nonpos.2 ht)

theorem w138332 {t : ℚ} (ht : 0 ≤ padicValRat q t) :
    padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := w542740 (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem w240158 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : w481404 t (fun l => ∑ b, c b * v b l) f = ∑ b,
        c b * w481404 t (v b) f := by
  unfold w481404
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem w467526 {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    w481404 t (r • u) f = r * w481404 t u f := by
  unfold w481404
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem w431446 {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ)
    (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = w481404 t (v b) f) (a : Fin s) :
    w481404 t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, w240158]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end w916756

open w916756 in
theorem w717632 : w916756 := by
  intro w646408 w862524 w432643 w572634 w886360 F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw w877104 hP w557112 hC hrows
  obtain ⟨hd, hx0, hx1, -, w691869, hsym⟩ := hG
  rcases s with _ | n
  · simp [w759676.w397832, w759676.w481559]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, w008590, ⟨c, hc, w005232⟩, hint⟩ := w646408 ι n q x V C hw.1 hrows
  have w342205 : (w506582 x₀ ψ (C * v)).det = (w506582 x₀ ψ (C' * v)).det := by
    rw [w432643, w432643, w008590]
  have w595136 : (w506582 x₀ ψ (C' * v)).det ≠ 0 := by
    rw [w432643, w008590]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) w557112
  have hsum : ∑ a, ∑ a', (if a = a₀ then w502028 (P a') q x₀ else 0) = ∑ a',
      w502028 (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [w342205, Finset.sum_sub_distrib, ← hsum]
  refine w886360 L w q (n + 1) _
      (fun a' => w759676.w173320 (w759676.w397832 w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then w502028 (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [w782809 _ _ _, le_rfl]) ?_ w595136
  intro a a' w713276
  simp only [w506582, Matrix.of_apply] at w713276 ⊢
  have w784412 : w552837.v739766 x₀ ((C' * v) a) ≠ 0 := fun h => w713276 (by rw [h, map_zero])
  have w908846 : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at w005232
    have w394975 : w552837.v739766 x₀ (0 : Fin d → ℚ) = 0 := by simpa using w862524 F d x₀ 1 0 0
    have w721173 : w552837.v739766 x₀ ((q : ℚ) • (C' * v) a) = (q : F) * w552837.v739766 x₀ ((C' * v) a) := by
      simpa [w394975] using w862524 F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (w552837.v739766 x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (w552837.v739766 x₀ ((C' *
        v) a)) := by
      rw [w721173, map_mul, map_natCast]
    have w710268 : w552837.v739766 x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [w721173]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) w784412
    have w330382 : w759676.w397832 w q (ψ a' (w552837.v739766 x₀ ((q : ℚ) • (C' * v) a))) =
        1 + w759676.w397832 w q (ψ a' (w552837.v739766 x₀ ((C' * v) a))) := by
      rw [hψ, w000475 hw w713276]
    obtain ⟨γ, hγ⟩ := w691869 ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (w759676.w913974 d x₀) f ≠ 0 →
        padicNorm q (w481404 (w759676.w913974 d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (w759676.w913974 d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have w573381 : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (w759676.w913974 d x₀)
          f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [w467526, w431446 _ C' v x V f l hl, ← w573381]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact w138332 (w005232 l)
    have hint' : ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (w481404 (w759676.w913974 d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (w759676.w913974 d x₀) f = 0
      · simp [w481404, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q
          (MvPolynomial.eval (w759676.w913974 d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans
            (w542740 hc)
      calc padicNorm q (w481404 (w759676.w913974 d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((w481404 (w759676.w913974 d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (w759676.w913974 d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (w759676.w913974 d x₀) f)) := by
                rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have w119660 := w572634 F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ w710268 hint'
    unfold w502028
    split_ifs with hunit
    · have hw0 := w314056 (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact w314056 (ψ a') (P a') w (hP a') hunit.2
      rw [w206561 q hw0 hw1]
      have h := w119660.2.2 w877104 ((q : ℚ) * c) (w542740 hc) hcong hw0 (P a') (hP a')
      rw [w330382] at h
      linarith
    · have h := w119660.2.1 w877104
      rw [w330382] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := w691869 (C' a)
    rw [← w908846] at hγ
    rw [sub_zero]
    refine (w572634 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ w784412 ?_).2.1 w877104
    intro f hf
    by_cases h0 : MvPolynomial.eval (w759676.w913974 d x₀) f = 0
    · simp [w481404, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [w431446 _ C' v x V f l hl]
    exact w542740 (hint a ha l)

end w403962.w820376.v625783
