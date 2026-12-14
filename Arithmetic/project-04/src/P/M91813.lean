import Mathlib
import P.M41171
import P.M55785
import P.M05344
import P.M72940

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace w733392.w556726.w221342

open w733392.w556726 w733392.w556726.A w733392.G MvPolynomial NumberField

noncomputable section

lemma w571015 (y : ℝ) : Real.log y ≤ Real.posLog y := by
  rw [Real.posLog]; exact le_max_right _ _

lemma v009028 {K1 : Type} [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (x : K1) :
    -Height.logHeight₁ x ≤ Real.log ‖ι x‖ := by
  have h := NumberField.logHeight₁_eq (x⁻¹)
  rw [Height.logHeight₁_inv] at h
  set w := InfinitePlace.mk ι
  have hw : w (x⁻¹) = ‖ι x‖⁻¹ := by rw [InfinitePlace.apply, map_inv₀, norm_inv]
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K1, Real.posLog (v x⁻¹) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x⁻¹) ≤ ∑ v : InfinitePlace K1, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K1 => (v.mult : ℝ) * Real.posLog (v x⁻¹))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x⁻¹) ≤ (w.mult : ℝ) * Real.posLog (w x⁻¹) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 := w571015 (w x⁻¹)
  have h5 : Real.log (w x⁻¹) = -Real.log ‖ι x‖ := by rw [hw, Real.log_inv]
  linarith

lemma w554235 {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) :
    w403893 (w619250 l1 r) = w619250 l1 r ∘ (fun o : Option (Fin 9) => o.elim 0 id) := by
  funext o
  cases o with
  | none => simp [w403893, w619250]
  | some j => rfl

lemma w379817 {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1)
    (G : MvPolynomial (Fin 9) ℤ) :
    Height.logHeight₁ (aeval (w619250 l1 r) G) ≤
      G.totalDegree * Height.logHeight (w619250 l1 r) + Module.finrank ℚ K1 * Real.log (w061632 G) := by
  have h := w733392.G.w045414 K1 (Fin 9) G (w619250 l1 r)
  have h2 : Height.logHeight (w403893 (w619250 l1 r)) ≤ Height.logHeight (w619250 l1 r) := by
    rw [w554235]; exact Height.logHeight_comp_le _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) G.totalDegree)
  linarith

lemma w161285 {l : ℂ} (Λ : v885827 l) : 1 ≤ Λ.N := by
  unfold v885827.N
  have hind := (LinearIndependent.pair_iff).1 Λ.L1.indep
  by_contra hN
  have hd : Λ.M.det = 0 := by omega
  rw [Matrix.det_fin_two] at hd
  have hd' : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) = 0 := by exact_mod_cast hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.w646646, Λ.hM1]; push_cast; linear_combination Λ.L2.ω₁ * hd'
  have e2 : ((Λ.M 1 0 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 0 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.w646646, Λ.hM1]; push_cast; linear_combination -Λ.L2.ω₂ * hd'
  have r1 := hind (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ)) (by simpa [Complex.real_smul] using e1)
  have r2 := hind (Λ.M 1 0 : ℝ) (-(Λ.M 0 0 : ℝ)) (by simpa [Complex.real_smul] using e2)
  have w024751 : Λ.M 0 0 = 0 := by have := r2.2; exact_mod_cast neg_eq_zero.mp this
  have w628058 : Λ.M 0 1 = 0 := by have := r1.2; exact_mod_cast neg_eq_zero.mp this
  have hw : Λ.L1.ω₁ = 0 := by rw [Λ.w646646, w024751, w628058]; simp
  have := (hind 1 0 (by simp [hw])).1
  exact one_ne_zero this

lemma w663510 {K1 : Type} [Field K1] [NumberField K1] (x : K1) : 0 ≤ w733392.v818239 x := by
  have h := w733392.G.w373690 K1 x
  have h0 := Height.zero_le_logHeight₁ x
  have hd : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  rw [h] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg hd (not_le.mp hneg)
  linarith

lemma w849280 (L d h w900349 lL T : ℝ) (w110546 : 1 ≤ d) (w954294 : 1000 * d * h ≤ L) (hh : 26 ≤ h)
    (w160814 : 26 * w900349 ≤ h) (w291585 : 0 ≤ w900349) (w717807 : lL ≤ L) (w457988 : 0 ≤ lL) (hT : 0 < T)
    (hL : 46000 ≤ L) :
    3 * T * (d * h) + d * (T * w900349 + 119 * T * lL) < L ^ 2 * T / 4 := by
  have w579870 : 0 < d := by linarith
  have e1 : d * h ≤ L / 1000 := by linarith
  have e2 : 26 * d ≤ L / 1000 := by nlinarith
  have w694113 : d * w900349 ≤ L / 26000 := by nlinarith
  have w033666 : d * lL ≤ d * L := mul_le_mul_of_nonneg_left w717807 w579870.le
  have w574061 : d * L ≤ L * L / 26000 := by nlinarith
  have w727708 : 3 * T * (d * h) ≤ 3 * T * (L / 1000) := by nlinarith
  have w586233 : d * (T * w900349 + 119 * T * lL) = T * (d * w900349) + 119 * T * (d * lL) := by ring
  have w734877 : T * (d * w900349) ≤ T * (L / 26000) := by nlinarith
  have w089285 : 119 * T * (d * lL) ≤ 119 * T * (L * L / 26000) := by nlinarith
  have w931234 : 3 * T * (L / 1000) + T * (L / 26000) + 119 * T * (L * L / 26000) < L ^ 2 * T / 4 := by
    have w762939 : 0 < T * L := by nlinarith
    nlinarith
  linarith

lemma w432998 (ℓ : ℕ) (w006114 : 46000 ≤ ℓ) :
    4 * w407988 ℓ ≤ w445784 ℓ ∧ w445784 ℓ ≤ ℓ ^ 30 ∧ 1 ≤ w445784 ℓ := by
  have h1 : 1 ≤ ℓ ^ 14 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * 10 ^ 5 ≤ ℓ ^ 2 := by nlinarith
  unfold w445784 w407988
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 14 ℓ (by omega)]
  · calc 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 ≤ ℓ ^ 2 * (ℓ ^ 14) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = ℓ ^ 30 := by ring
  · nlinarith

lemma w004009 {l : ℂ} (Λ : v885827 l) (ℓ a T : ℕ) (hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ)
    (ha : a ≤ T) (hT : 1 ≤ T) (hN : 1 ≤ Λ.N) (hℓ : 1 ≤ ℓ) :
    ∑ i, (w569478 Λ a i).natAbs ≤ 10 * Λ.N * ℓ * T := by
  have e : ∑ i, (w569478 Λ a i).natAbs = (Λ.M 0 0 + a * Λ.M 0 1).natAbs +
      (Λ.M 1 0 + a * Λ.M 1 1).natAbs + 1 + a := by
    simp [w569478, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have a1 : (Λ.M 0 0 + a * Λ.M 0 1).natAbs ≤ (Λ.M 0 0).natAbs + a * (Λ.M 0 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have a2 : (Λ.M 1 0 + a * Λ.M 1 1).natAbs ≤ (Λ.M 1 0).natAbs + a * (Λ.M 1 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have w747348 := Nat.mul_le_mul_left a (hM 0 1)
  have w583709 := Nat.mul_le_mul_left a (hM 1 1)
  have c1 := hM 0 0
  have c2 := hM 1 0
  have w238911 : 1 ≤ Λ.N * ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : a * (2 * Λ.N * ℓ) ≤ T * (2 * Λ.N * ℓ) := Nat.mul_le_mul_right _ ha
  have h1 : Λ.N * ℓ ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_right _ hT
  have h2 : T ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_left _ w238911
  nlinarith

lemma w117296 (ℓ N T k S : ℕ) (w006114 : 46000 ≤ ℓ) (hN : 1 ≤ N) (hk : k ≤ T)
    (hS : S ≤ 10 * N * ℓ * T) (hD : 4 * w407988 ℓ ≤ T) (w967419 : T ≤ ℓ ^ 30) (w857782 : 1 ≤ T) :
    w407988 ℓ ^ 4 * 2 ^ T * (8 * S * (4 * w407988 ℓ + 2 * k)) ^ k ≤ N ^ T * ℓ ^ (119 * T) := by
  have w848464 : 1 ≤ ℓ := by omega
  have base : 8 * S * (4 * w407988 ℓ + 2 * k) ≤ N * ℓ ^ 62 := by
    have s1 : 8 * S * (4 * w407988 ℓ + 2 * k) ≤ 8 * (10 * N * ℓ * T) * (3 * T) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (by omega)
    have s2 : 8 * (10 * N * ℓ * T) * (3 * T) = 240 * N * ℓ * (T * T) := by ring
    have w624511 : T * T ≤ ℓ ^ 30 * ℓ ^ 30 := Nat.mul_le_mul w967419 w967419
    have w886459 : 240 * N * ℓ * (T * T) ≤ ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) w624511
    have w407511 : ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) = N * ℓ ^ 62 := by ring
    omega
  have hb1 : 1 ≤ N * ℓ ^ 62 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p1 : (8 * S * (4 * w407988 ℓ + 2 * k)) ^ k ≤ (N * ℓ ^ 62) ^ T :=
    (Nat.pow_le_pow_left base k).trans (Nat.pow_le_pow_right hb1 hk)
  have p2 : w407988 ℓ ^ 4 ≤ ℓ ^ (56 * T) := by
    unfold w407988
    rw [← pow_mul]
    exact Nat.pow_le_pow_right w848464 (by omega)
  have w042049 : 2 ^ T ≤ ℓ ^ T := Nat.pow_le_pow_left (by omega) T
  calc w407988 ℓ ^ 4 * 2 ^ T * (8 * S * (4 * w407988 ℓ + 2 * k)) ^ k
      ≤ ℓ ^ (56 * T) * ℓ ^ T * (N * ℓ ^ 62) ^ T := Nat.mul_le_mul (Nat.mul_le_mul p2 w042049) p1
    _ = N ^ T * ℓ ^ (119 * T) := by ring

lemma w546331 (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log (6 * N) := by
  have w911673 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log 6 ≤ Real.log (6 * N) := Real.log_le_log (by norm_num) (by nlinarith)
  linarith

theorem w433873 (h2g : w311539) : w427811 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F w795580 hc a ha k hk w740289
  obtain ⟨lam, hl, hγ⟩ := w718088 H F a k
  set G := bind₁ lam ((⇑(w579783 (w569478 Λ a)))^[k] (rename w247689 F)) with hG
  by_contra w713276
  have hL := v009028 ι (aeval (w619250 l1 r) G)
  rw [← hγ] at hL
  have hpos : 0 < ‖w868153 Λ F a k‖ := norm_pos_iff.mpr w713276
  have w974735 : Real.log ‖w868153 Λ F a k‖ ≤ -(w687699 ℓ * w445784 ℓ / 4) := by
    have := Real.log_le_log hpos w740289
    rwa [Real.log_exp] at this
  have hN := w161285 Λ
  obtain ⟨hD, w967419, w857782⟩ := w432998 ℓ H.w006114
  have hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ := by
    intro i j
    have h1 := h2g l Λ ℓ K1 ι l1 r H i j
    have h2 : ((Λ.M i j).natAbs : ℝ) = |(Λ.M i j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((Λ.M i j).natAbs : ℝ) ≤ ((2 * Λ.N * ℓ : ℕ) : ℝ) := by
      rw [h2]; push_cast; exact h1
    exact_mod_cast h3
  have hS := w004009 Λ ℓ a (w445784 ℓ) hM ha w857782 hN (by have := H.w006114; omega)
  obtain ⟨w096494, w784273⟩ := w004589 (w407988 ℓ) (w445784 ℓ) k F w795580 hc (w569478 Λ a) lam hl
  have hB := w117296 ℓ Λ.N (w445784 ℓ) k _ H.w006114 hN hk.le hS hD w967419 w857782
  have hnorm : w061632 G ≤ Λ.N ^ w445784 ℓ * ℓ ^ (119 * w445784 ℓ) := w784273.trans hB
  have w774704 := w379817 l1 r G
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast hN
  have w848464 : (1 : ℝ) ≤ ℓ := by have := H.w006114; exact_mod_cast (show 1 ≤ ℓ by omega)
  have w048902 : 0 ≤ Real.log Λ.N := Real.log_nonneg hN1
  have w457988 : 0 ≤ Real.log ℓ := Real.log_nonneg w848464
  have w463900 : Real.log (w061632 G) ≤ w445784 ℓ * Real.log Λ.N + 119 * w445784 ℓ * Real.log ℓ := by
    rcases Nat.eq_zero_or_pos (w061632 G) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (w061632 G : ℝ) ≤ (Λ.N : ℝ) ^ w445784 ℓ * (ℓ : ℝ) ^ (119 * w445784 ℓ) := by
        exact_mod_cast hnorm
      have h2 := Real.log_le_log (by exact_mod_cast h0) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
  set d := (Module.finrank ℚ K1 : ℝ) with hd
  have w110546 : 1 ≤ d := by
    have : 0 < Module.finrank ℚ K1 := Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have w527667 : Height.logHeight (w619250 l1 r) ≤ d * v750528 l1 Λ.N := by
    have := H.hh
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have w289786 := Height.logHeight_nonneg (w619250 l1 r)
  have w156958 : 26 * Real.log (6 * Λ.N) ≤ v750528 l1 Λ.N := by
    unfold v750528; have := w663510 l1; linarith
  have w599581 := w546331 Λ.N hN
  have w160814 : Real.log Λ.N ≤ Real.log (6 * Λ.N) := Real.log_le_log (by linarith) (by linarith)
  have w717807 : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w842912 : (G.totalDegree : ℝ) ≤ 3 * w445784 ℓ := by
    have : G.totalDegree ≤ 3 * w445784 ℓ := w096494.trans (by omega)
    exact_mod_cast this
  have w404670 : (0 : ℝ) < w445784 ℓ := by exact_mod_cast w857782
  have key := w849280 (ℓ : ℝ) d (v750528 l1 Λ.N) (Real.log Λ.N) (Real.log ℓ) (w445784 ℓ) w110546 H.hd
    (by linarith) (by linarith) w048902 w717807 w457988 w404670 (by exact_mod_cast H.w006114)
  have c1 : (G.totalDegree : ℝ) * Height.logHeight (w619250 l1 r) ≤ 3 * w445784 ℓ * (d * v750528 l1 Λ.N) :=
    mul_le_mul w842912 w527667 w289786 (by positivity)
  have c2 : d * Real.log (w061632 G) ≤ d * (w445784 ℓ * Real.log Λ.N + 119 * w445784 ℓ * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left w463900 (by linarith)
  have e : w687699 ℓ * w445784 ℓ / 4 = (ℓ : ℝ) ^ 2 * w445784 ℓ / 4 := by simp [w687699]
  linarith

end

end w733392.w556726.w221342
