import P.M79335
import P.M35560

noncomputable section
namespace w439130.v274497
open Polynomial NumberField Module w439130.One

private theorem w627330 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : v739766 x₀ (π • u) = algebraMap k F π * v739766 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [v739766]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem w467526 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k) (f : MvPolynomial (Fin d) ℚ) :
    w481404 t (π • u) f = π * w481404 t u f := by
  simp only [w481404, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem w725972 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : w481404 t u f = 0 := by
  simp only [w481404, h, div_zero]

private theorem w495258 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem w789708 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (w495258 v)

theorem w254838 : w127685 := by
  intro hSB w498694 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 w953168 hπ w691869 hc hint
  obtain ⟨m, hm, w106157⟩ := w953168
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have w595136 : 0 < N := zero_lt_one.trans hN1
  have w059498 : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have w378614 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have w721173 : P (v739766 x₀ u) * P (algebraMap k F π) = P (v739766 x₀ (π • u)) := by
    rw [w627330, map_mul, mul_comm]
  by_cases w452736 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [w452736]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (w059498 _) (w059498 _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have w772612 : w π = N⁻¹ := by
    rw [(w498694 k w).1 π w452736, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := w691869 π
  have hbound : ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (w481404 (w913974 k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [w467526, w106157]
    refine pow_le_one₀ (w378614 _) ?_
    by_cases ha : MvPolynomial.aeval (w913974 k d x₀) f = 0
    · simp [w725972 _ _ _ ha]
    have h := hint f hf ha
    set L := w481404 (w913974 k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (w789708          w o) (w378614 _) w595136.le
            _ = N := mul_one N
    rw [map_mul, w772612]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 w595136.le)
      _ = 1 := inv_mul_cancel₀ w595136.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ (Or.inl (w495258 P)) hbound
  refine ⟨by rw [w721173]; exact h1, fun q hq w877104 w158248 => ?_⟩
  obtain ⟨w536068, h2b⟩ := h2 q hq w877104 w158248
  refine ⟨by rw [w721173]; exact w536068, fun hx => ?_⟩
  rw [w721173]
  have w499776 : P (d.factorial : F) = 1 :=
    w439130.v274497.w559890 F P.1 q d.factorial hq (w495258 P) w158248
      (by rw [hq.dvd_factorial, not_le]; exact w877104)
  have w986794 : w (d.factorial : k) = 1 := by
    have h := w106157 (d.factorial : k)
    rw [map_natCast, w499776] at h
    exact (pow_eq_one_iff_of_nonneg (w378614 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [w106157, map_mul, w772612]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 w595136.le) (w378614 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 w595136.le)
      _ = 1 := inv_mul_cancel₀ w595136.ne'
  intro f hf ha
  have w472461 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f) =
      order w (MvPolynomial.aeval (w913974 k d x₀) f) := by
    have w713276 : (d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have w573381 := (w498694 k w).1 _ w713276
    rw [map_mul, map_pow, w986794, one_pow, one_mul, (w498694 k w).1 _ ha] at w573381
    have := zpow_right_injective₀ w595136 hN1.ne' w573381
    omega
  refine ⟨order w (MvPolynomial.aeval (w913974 k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [w106157, (w498694 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [w467526, w106157, show π * w481404 (w913974 k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (w913974 k d x₀) f) : k) = π * (w481404 (w913974 k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f) : k)) by rw [w472461]; ring,
      map_mul, w772612]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 w595136.le) (w378614 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 w595136.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end w439130.v274497
