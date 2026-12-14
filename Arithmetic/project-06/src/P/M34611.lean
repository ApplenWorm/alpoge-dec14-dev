import P.M24014

noncomputable section
namespace w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero D

private lemma w324144 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Real.log_nonneg (Height.one_le_mulHeight₁ x)) (Nat.cast_nonneg _)

private lemma w441119 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  have h' : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := Int.cast_le.mpr h
  simpa [Int.cast_abs] using h'

private lemma w508767 {K : Type} [Field K] (i : K →+* w340002) {G : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hG : G.totalDegree ≤ δ) (w534596 : w650212 (MvPolynomial.map i G)) : 1 ≤ δ := by
  by_contra hδ
  have h0 : G.totalDegree = 0 := by omega
  have hirr := w534596.1
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, MvPolynomial.map_C] at hirr
  by_cases hc : i (G.coeff 0) = 0
  · rw [hc, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((Ne.isUnit hc).map MvPolynomial.C)

private lemma w529708 {X H L S Q c u v Y₁ Y₂ : ℝ} {e f : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (he : 208 ≤ e) (hf : 6 ≤ f) (hS : S ≤ X ^ 200 * (H + 1)) (hQ : Q ≤ 1 + S + L)
    (w207278 : 0 ≤ Y₁) (w019538 : Y₁ ≤ X ^ e) (w049951 : Y₂ ≤ X ^ f) (hc0 : 0 ≤ c) (hc : c ≤ X ^ 6)
    (w573381 : v ≤ Y₁ * Q + Y₂) (hu : u ≤ c * (H + 1 + v)) :
    u ≤ X ^ (2 * e) * (H + L + 1) + X ^ (2 * f) := by
  have hX1 : 1 ≤ X := by linarith
  set A := H + L + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  have w164283 : 1 ≤ X ^ 200 := one_le_pow₀ hX1
  have h1 : 1 + S + L ≤ X ^ 201 * A := by
    have hS' : S ≤ X ^ 200 * A := hS.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hL' : 1 + L ≤ X ^ 200 * A := by nlinarith
    calc 1 + S + L ≤ 2 * (X ^ 200 * A) := by linarith
      _ ≤ X * (X ^ 200 * A) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ 201 * A := by ring
  have h2 : v ≤ X ^ e * (X ^ 201 * A) + X ^ f := by
    have : Y₁ * Q ≤ X ^ e * (X ^ 201 * A) :=
      calc Y₁ * Q ≤ Y₁ * (X ^ 201 * A) := mul_le_mul_of_nonneg_left (hQ.trans h1) w207278
        _ ≤ X ^ e * (X ^ 201 * A) := mul_le_mul_of_nonneg_right w019538 (by positivity)
    linarith
  have h3 : u ≤ X ^ 6 * (H + 1 + (X ^ e * (X ^ 201 * A) + X ^ f)) :=
    calc u ≤ c * (H + 1 + v) := hu
      _ ≤ c * (H + 1 + (X ^ e * (X ^ 201 * A) + X ^ f)) := mul_le_mul_of_nonneg_left (by linarith) hc0
      _ ≤ X ^ 6 * (H + 1 + (X ^ e * (X ^ 201 * A) + X ^ f)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
  have h4 : X ^ 6 * (H + 1) ≤ X ^ (e + 207) * A :=
    mul_le_mul (pow_le_pow_right₀ hX1 (by omega)) (by linarith) (by linarith) (by positivity)
  have h5 : 2 * X ^ (e + 207) ≤ X ^ (2 * e) :=
    calc 2 * X ^ (e + 207) ≤ X * X ^ (e + 207) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ (e + 208) := by ring
      _ ≤ X ^ (2 * e) := pow_le_pow_right₀ hX1 (by omega)
  have w911673 : X ^ (f + 6) ≤ X ^ (2 * f) := pow_le_pow_right₀ hX1 (by omega)
  calc u ≤ X ^ 6 * (H + 1 + (X ^ e * (X ^ 201 * A) + X ^ f)) := h3
    _ = X ^ 6 * (H + 1) + X ^ (e + 207) * A + X ^ (f + 6) := by ring
    _ ≤ X ^ (2 * e) * A + X ^ (2 * f) := by nlinarith

private lemma w779840 {X H L S u : ℝ} {e f : ℕ} (hX : 1 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (he : 200 ≤ e)
    (hS : S ≤ X ^ 200 * (H + 1)) (hu : u ≤ S) : u ≤ X ^ (2 * e) * (H + L + 1) + X ^ (2 * f) := by
  have h1 : X ^ 200 * (H + 1) ≤ X ^ (2 * e) * (H + L + 1) :=
    mul_le_mul (pow_le_pow_right₀ hX (by omega)) (by linarith) (by linarith) (by positivity)
  have h2 : 0 ≤ X ^ (2 * f) := by positivity
  linarith

private lemma v022012 (δ N d : ℕ) (hN : N ≤ δ) :
    15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
  calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
    _ = 420 * δ ^ 10 * d := by ring
    _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 := by
      gcongr
      · norm_num
      · exact Nat.le_self_pow (by norm_num) d
    _ = (15 * δ * d) ^ 10 := by ring

theorem w685887 : w656739 := by
  intro w883164 w734784 d δ K _ _ i G H hd hG w534596 hH P hP j
  obtain ⟨N, w168020, G', α, β, lam, w196031, hsum, w557215⟩ := w883164 δ K i G H hG w534596 hH
  rw [hd] at hsum w557215
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ1 : 1 ≤ δ := w508767 i hG w534596
  have w152520 : 0 ≤ H := (w324144 _).trans (hH 0)
  have w262360 := w441119 K
  have w899938 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w999239 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ w110546
  have he : 208 ≤ 10 ^ 14 * d ^ 3 :=
    calc 208 ≤ 10 ^ 14 * 1 := by norm_num
      _ ≤ 10 ^ 14 * d ^ 3 := Nat.mul_le_mul_left _ w999239
  have hf : 6 ≤ 10 ^ 39 * d ^ 3 :=
    calc 6 ≤ 10 ^ 39 * 1 := by norm_num
      _ ≤ 10 ^ 39 * d ^ 3 := Nat.mul_le_mul_left _ w999239
  rw [show 2 * 10 ^ 14 * d ^ 3 = 2 * (10 ^ 14 * d ^ 3) by ring,
    show 2 * 10 ^ 39 * d ^ 3 = 2 * (10 ^ 39 * d ^ 3) by ring]
  have hX2 : (2 : ℝ) ≤ 15 * δ * d := by nlinarith
  have hX1 : (1 : ℝ) ≤ 15 * δ * d := by linarith
  have hS : ((δ : ℝ) * d + 2) ^ 200 * (H + 1) ≤ (15 * δ * d : ℝ) ^ 200 * (H + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (by linarith)
  have w285423 : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hc : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) _
  rcases w557215 P hP j with w740289 | ⟨s, t, hst, w462405⟩
  · exact w779840 (e := 10 ^ 14 * d ^ 3) hX1 w152520 w262360 (by omega) hS w740289
  · have hT := w734784 (28 * δ ^ 9) N d K hd G' α β lam w196031 s t hst
    have w763730 : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
    have w427360 : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
      exact_mod_cast v022012 δ N d w168020
    have w019538 : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ^ (10 ^ 13 * d ^ 3) ≤
        (15 * δ * d : ℝ) ^ (10 ^ 14 * d ^ 3) := by
      calc _ ≤ ((15 * δ * d : ℝ) ^ 10) ^ (10 ^ 13 * d ^ 3) := pow_le_pow_left₀ w763730 w427360 _
        _ = _ := by rw [← pow_mul, show 10 * (10 ^ 13 * d ^ 3) = 10 ^ 14 * d ^ 3 by ring]
    have w049951 : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ^ (10 ^ 38 * d ^ 3) ≤
        (15 * δ * d : ℝ) ^ (10 ^ 39 * d ^ 3) := by
      calc _ ≤ ((15 * δ * d : ℝ) ^ 10) ^ (10 ^ 38 * d ^ 3) := pow_le_pow_left₀ w763730 w427360 _
        _ = _ := by rw [← pow_mul, show 10 * (10 ^ 38 * d ^ 3) = 10 ^ 39 * d ^ 3 by ring]
    generalize ((δ : ℝ) * d + 2) ^ 200 * (H + 1) = S at hsum hS
    exact w529708 hX2 w152520 w262360 he hf hS (by linarith only [hsum]) (pow_nonneg w763730 _) w019538 w049951
      (pow_nonneg (by positivity) _) hc hT w462405

end w439130.w845435
