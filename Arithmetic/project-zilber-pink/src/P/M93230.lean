import P.M87434

noncomputable section
namespace w439130.w906888
open NumberField MvPolynomial

private theorem w161012 {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]

private theorem w831944 {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w290285 : w223650 := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have w404670 : ∀ P : MvPolynomial (Fin r) ℤ, (w576920 s P).coeff 0 = aeval s P := fun P => by
    exact w831944 s P
  have w336326 : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : w576920 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, w576920 s (X i * ω j - ∑ k, C (t j k) * ω k) * w576920 s (L j) := by
    simp only [w576920, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, w404670, w336326, zero_mul]
  · simp only [coeff_sum, w161012 h, w404670, w336326, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have w745081 : ∀ j, (w576920 s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (w576920 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ := by
      intro j
      have e : w576920 s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * w576920 s (ω j) - ∑ k, C (t j k : 𝓞 F) * w576920 s (ω k) := by
        simp [w576920]
      rw [e, coeff_sub, w161012 h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, w404670]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (w576920 s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (w576920 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (w576920 s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (w576920 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (w576920 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [w745081 j, hsplit j], Finset.sum_add_distrib, key,
      add_zero, hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]

theorem w253439 : w223650 := w290285

end w439130.w906888
