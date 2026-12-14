module
public import P.M10924

@[expose] public section

namespace w387988

open PowerSeries Complex Filter Topology

private def w545863 {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w : R) : R :=
  (2 * Y₁ * Z₃ - 3 * Z₂ ^ 2) * (x + c) ^ 2 * (w ^ 2 * (x * w + c) ^ 2) +
    Y₁ ^ 4 * ((j + x * w) ^ 2 - 1968 * (j + x * w) + 2654208) * (x + c) ^ 2 -
    Y₁ ^ 2 * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) * (w ^ 2 * (x * w + c) ^ 2)

private def w591247 {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w e p G H δ : R) : R :=
  (2 * (p * (Z₃ + e * H) + Y₁ * H) - 3 * G * (2 * Z₂ + e * G)) * (x + c) ^ 2 *
      ((w + e * δ) ^ 2 * (x * (w + e * δ) + c) ^ 2) +
    (2 * Y₁ * Z₃ - 3 * Z₂ ^ 2) * (x + c) ^ 2 *
      (δ * (w + e * δ + w) * (x * (w + e * δ) + c) ^ 2 +
        w ^ 2 * (x * δ * (x * (w + e * δ) + c + x * w + c))) +
    p * ((Y₁ + e * p) ^ 3 + (Y₁ + e * p) ^ 2 * Y₁ + (Y₁ + e * p) * Y₁ ^ 2 + Y₁ ^ 3) *
      ((j + x * (w + e * δ)) ^ 2 - 1968 * (j + x * (w + e * δ)) + 2654208) * (x + c) ^ 2 +
    Y₁ ^ 4 * (x * δ * (x * (w + e * δ) + x * w + 2 * j - 1968)) * (x + c) ^ 2 -
    (p * (Y₁ + e * p + Y₁) * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) *
        ((w + e * δ) ^ 2 * (x * (w + e * δ) + c) ^ 2) +
      Y₁ ^ 2 * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) *
        (δ * (w + e * δ + w) * (x * (w + e * δ) + c) ^ 2 +
          w ^ 2 * (x * δ * (x * (w + e * δ) + c + x * w + c))))

private lemma w695517 {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w e p G H δ : R) :
    w545863 x c j (Y₁ + e * p) (Z₂ + e * G) (Z₃ + e * H) (w + e * δ) -
        w545863 x c j Y₁ Z₂ Z₃ w = e * w591247 x c j Y₁ Z₂ Z₃ w e p G H δ := by
  unfold w545863 w591247
  ring

private lemma w062497 {R : Type*} [CommRing R] (c j Y₁ w p G H δ : R) :
    w591247 0 c j Y₁ 0 0 w 0 p G H δ =
      2 * Y₁ * H * c ^ 2 * (w ^ 2 * c ^ 2) + 4 * p * Y₁ ^ 3 * (j ^ 2 - 1968 * j + 2654208) * c ^ 2 -
        (2 * p * Y₁ * (j ^ 2 - 1968 * j + 2654208) * (w ^ 2 * c ^ 2) +
          Y₁ ^ 2 * (j ^ 2 - 1968 * j + 2654208) * (2 * δ * w * c ^ 2)) := by
  unfold w591247
  ring

private lemma w826836 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x c j Y₁ Z₂ Z₃ w e p G H δ : R) :
    f (w591247 x c j Y₁ Z₂ Z₃ w e p G H δ) =
      w591247 (f x) (f c) (f j) (f Y₁) (f Z₂) (f Z₃) (f w) (f e) (f p) (f G) (f H)
        (f δ) := by
  simp only [w591247, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma w592246 (n : ℕ) (g : ℂ⟦X⟧) :
    derivative (X ^ (n + 1) * g) = X ^ n * ((n + 1 : ℂ⟦X⟧) * g + X * derivative g) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private lemma w915099 (n : ℕ) (g : ℂ⟦X⟧) :
    X * derivative (X ^ n * g) = X ^ n * ((n : ℂ⟦X⟧) * g + X * derivative g) := by
  rcases n with _ | n
  · simp
  · rw [w592246]
    push_cast
    ring

private lemma w197004 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {u : ℂ} {φ w : ℂ⟦X⟧}
    (hφ : w650034 (j₀ : ℂ) u φ) (hw : φ = X * w) :
    w545863 X (C (2 * (j₀ : ℂ) - 1728)) (C (j₀ : ℂ)) (derivative φ)
      (X * derivative (derivative φ)) (X ^ 2 * derivative (derivative (derivative φ))) w = 0 := by
  obtain ⟨-, -, h⟩ := hφ
  have h' := h _ _ rfl rfl
  have hX : (X : ℂ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
  refine (mul_eq_zero.mp ?_).resolve_left hX
  unfold w545863
  rcases hj with rfl | rfl
  · simp only [Int.cast_zero, mul_zero, zero_sub, map_zero, zero_add, map_neg, map_ofNat] at h' ⊢
    rw [hw] at h' ⊢
    linear_combination h'
  · simp only [Int.cast_ofNat, map_sub, map_mul, map_ofNat] at h' ⊢
    rw [hw] at h' ⊢
    linear_combination h'

theorem w669369 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {u : ℂ} (hu : u ≠ 0) {φ ψ : ℂ⟦X⟧}
    (h₁ : w650034 (j₀ : ℂ) u φ) (h₂ : w650034 (j₀ : ℂ) u ψ) : φ = ψ := by
  by_contra w713276
  have hex : ∃ n, coeff n φ ≠ coeff n ψ := by
    by_contra h
    exact w713276 (ext fun n ↦ not_not.mp fun hn ↦ h ⟨n, hn⟩)
  classical
  obtain ⟨n, hn, w159613⟩ : ∃ n, coeff n φ ≠ coeff n ψ ∧ ∀ m < n, coeff m φ = coeff m ψ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ not_not.mp (Nat.find_min hex hm)⟩
  obtain ⟨δ, hδ⟩ : X ^ n ∣ φ - ψ :=
    X_pow_dvd_iff.mpr fun m hm ↦ by rw [map_sub, w159613 m hm, sub_self]
  have w522544 : constantCoeff δ ≠ 0 := by
    intro h0
    apply hn
    have := congrArg (coeff n) hδ
    simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, h0, map_sub, sub_eq_zero] at this
    exact this
  have w519175 : constantCoeff φ = 0 := h₁.1
  have w092126 : coeff 1 φ = u := h₁.2.1
  have w706071 : constantCoeff ψ = 0 := h₂.1
  have w938503 : coeff 1 ψ = u := h₂.2.1
  have hn2 : 2 ≤ n := by
    by_contra hlt
    interval_cases n
    · exact hn (by
        rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, w519175, w706071])
    · exact hn (w092126.trans w938503.symm)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨v, w573381⟩ : X ∣ ψ := X_dvd_iff.mpr w706071
  have w961853 : constantCoeff v = u := by
    rw [← w938503, w573381, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  set e : ℂ⟦X⟧ := X ^ (k + 1) with he
  have hφ : φ = ψ + X ^ (k + 2) * δ := by rw [← hδ]; ring
  have hw : φ = X * (v + e * δ) := by rw [hφ, w573381, he]; ring
  set p : ℂ⟦X⟧ := ((k + 1 : ℕ) + 1 : ℂ⟦X⟧) * δ + X * derivative δ with hp
  have hf1 : derivative (X ^ (k + 2) * δ) = e * p := by
    rw [w592246, he, hp]
  set G : ℂ⟦X⟧ := ((k : ℕ) + 1 : ℂ⟦X⟧) * p + X * derivative p with hG
  have hf2 : derivative (derivative (X ^ (k + 2) * δ)) = X ^ k * G := by
    rw [hf1, he, w592246]
  set H : ℂ⟦X⟧ := ((k : ℕ) : ℂ⟦X⟧) * G + X * derivative G with hH
  have w698407 : X * derivative (derivative (derivative (X ^ (k + 2) * δ))) = X ^ k * H := by
    rw [hf2, w915099]
  have hY : derivative φ = derivative ψ + e * p := by rw [hφ, map_add, hf1]
  have w369588 : X * derivative (derivative φ) = X * derivative (derivative ψ) + e * G := by
    rw [hφ, map_add, map_add, mul_add, hf2, he]; ring
  have w916030 : X ^ 2 * derivative (derivative (derivative φ)) =
      X ^ 2 * derivative (derivative (derivative ψ)) + e * H := by
    have : X ^ 2 * derivative (derivative (derivative (X ^ (k + 2) * δ))) = e * H := by
      rw [pow_two, mul_assoc, w698407, he]; ring
    rw [hφ, map_add, map_add, map_add, mul_add, this]
  have w624925 := w197004 hj h₁ hw
  have w921485 := w197004 hj h₂ w573381
  rw [w916030, w369588, hY] at w624925
  have hdiff := w695517 X (C (2 * (j₀ : ℂ) - 1728)) (C (j₀ : ℂ)) (derivative ψ)
    (X * derivative (derivative ψ)) (X ^ 2 * derivative (derivative (derivative ψ))) v e p G H δ
  rw [w624925, w921485, sub_zero, eq_comm, mul_eq_zero] at hdiff
  have he0 : e ≠ 0 := pow_ne_zero _ X_ne_zero
  have hQ := congrArg constantCoeff (hdiff.resolve_left he0)
  rw [w826836, map_zero] at hQ
  have c1 : constantCoeff (derivative ψ) = u := by
    rw [w573381, Derivation.leibniz, derivative_X]
    simp [w961853]
  have c2 : constantCoeff e = 0 := by simp [he]
  have cp : constantCoeff p = ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hp, map_add, map_mul, map_natCast, map_one, constantCoeff_X, zero_mul, add_zero]
    push_cast
    ring
  have cG : constantCoeff G = ((k : ℂ) + 1) * ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hG, map_add, map_mul, map_natCast, map_one, constantCoeff_X, zero_mul, add_zero,
      cp]
    ring
  have cH : constantCoeff H = (k : ℂ) * ((k : ℂ) + 1) * ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hH, map_add, map_mul, map_natCast, constantCoeff_X, zero_mul, add_zero, cG]
    ring
  simp only [constantCoeff_X, constantCoeff_C, map_mul, map_pow, zero_mul, c1, c2, cp, cH,
    w961853, zero_pow two_ne_zero] at hQ
  rw [w062497] at hQ
  have w578897 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rcases hj with rfl | rfl
  · have h32 : (3 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 2 ≠ 0)
    have w341115 : (3 * (k : ℂ) + 4) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 4 ≠ 0)
    push_cast at hQ
    have : u ^ 3 * constantCoeff δ * ((k : ℂ) + 1) * (3 * (k : ℂ) + 2) * (3 * (k : ℂ) + 4) = 0 := by
      linear_combination hQ / (2 * 2985984 * 331776)
    simp [hu, w522544, w578897, h32, w341115] at this
  · have h21 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have h23 : (2 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
    push_cast at hQ
    have : u ^ 3 * constantCoeff δ * ((k : ℂ) + 1) * (2 * (k : ℂ) + 1) * (2 * (k : ℂ) + 3) = 0 := by
      linear_combination hQ / (2 * 2985984 * 746496)
    simp [hu, w522544, w578897, h21, h23] at this

end w387988
