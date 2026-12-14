import P.M73302

noncomputable section
namespace w439130.w660845.v743419
open MvPolynomial
open w439130.D (w933866 w991243 w330585)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {ω : Fin 3 → ℕ}

def w534908 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ω : Fin 3 → ℕ) (e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map w933866 f).IsWeightedHomogeneous ω e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous ω (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) f).coeff 0 = w330585 K (MvPolynomial.map w933866 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) f).coeff 1 =
      ∑ j, w330585 K (MvPolynomial.pderiv j (MvPolynomial.map w933866 f) ^ p) * MvPolynomial.X (j, 1) + w330585 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map w933866 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map w933866 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map w933866 f)

omit [CharP K p] in
theorem w046399 (e : ℕ) : w534908 p K ω e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem w772150 (c : WittVector p K) : w534908 p K ω 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, w330585, rename_C]
    rfl
  · simp [w330585, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem w987733 (i : Fin 3) : w534908 p K ω (ω i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [w991243, w330585]
  · fin_cases i <;> simp [w991243, w330585, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

theorem w534908.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : w534908 p K ω e g)
    (hh : w534908 p K ω e h) : w534908 p K ω e (g + h) := by
  obtain ⟨hg0, C1, w821773, hg1, hg2, hg3⟩ := hg
  obtain ⟨w767044, w171972, w221389, w420040, w004599, w331345⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add w767044,
    C1 + w171972 + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map w933866 g, MvPolynomial.map w933866 h]
      (D.w183744 p), ?_, ?_, ?_, ?_⟩
  · exact (w821773.add w221389).add (D.w099225 (D.w306942 p) hg0 w767044)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, w420040, map_add, map_add]
  · rw [eval₂_add, D.w059716, hg1, w420040, hg2, w004599, map_add (MvPolynomial.map w933866), ← D.w880668]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map w933866), map_add, map_add, hg3, w331345, D.w621623,
      D.w631374, D.w045935]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_pow_char]
    ring

theorem w534908.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : w534908 p K ω e₁ g)
    (hh : w534908 p K ω e₂ h) : w534908 p K ω (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, w821773, hg1, hg2, hg3⟩ := hg
  obtain ⟨w767044, w171972, w221389, w420040, w004599, w331345⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul w767044,
    MvPolynomial.map w933866 g ^ p * w171972 + MvPolynomial.map w933866 h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have w456038 := (hg0.pow p).mul w221389
    have w475049 := (w767044.pow p).mul w821773
    have w247127 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have w187560 : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [w247127] at w456038
    rw [w187560] at w475049
    exact w456038.add w475049
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, w420040, map_mul, map_mul]
  · rw [eval₂_mul, D.v560718, hg1, w420040, hg2, w004599]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map w933866)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, w331345, mul_zero, add_zero]
    rw [add_pow_char]
    have w462571 : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [w462571]
    ring

theorem w534908.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : w534908 p K ω e g) (n : ℕ) :
    w534908 p K ω (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using w772150 (p := p) (K := K) (ω := ω) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem w402866 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    w534908 p K ω (Finsupp.weight ω m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight ω m = 0 + (m 0 * ω 0 + m 1 * ω 1 + m 2 * ω 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (w772150 c).mul ((((w987733 0).pow _).mul ((w987733 1).pow _)).mul ((w987733 2).pow _))

theorem w307472 {e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous ω e) : w534908 p K ω e f := by
  rw [f.as_sum]
  refine Finset.sum_induction _ (w534908 p K ω e) (fun _ _ h1 h2 => h1.add h2) (w046399 e) ?_
  intro m hm
  have hm' := w402866 (ω := ω) m (f.coeff m)
  rwa [hf (mem_support_iff.mp hm)] at hm'

end w439130.w660845.v743419
