import P.M43338
import P.M04365
import P.M11848

noncomputable section
namespace w439130.D
open NumberField Polynomial w357961
open w357961.w080701 (w702044)

def w712640 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section Lemmas

variable {F : Type} [Field F] [NumberField F]

private theorem w929793 {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {D : ℕ}
    (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have w795580 : ∀ m ∈ P.support, m 0 + m 1 = D := by
    intro m hm
    have h := hP (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa [Fin.sum_univ_two] using h
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) ?_ ?_
        · intro m hm
          have := w795580 m hm
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro m hm m' hm' h
          have h1 := w795580 m hm
          have h2 := w795580 m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem w165927 {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : w933866 (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, w573381⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : w702044 p) = 0 := by
    have := congrArg (w933866.comp σ) w573381
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (w702044 p) p] at h1
  exact Int.natCast_dvd.2 h1

private theorem w846209 {R S σ : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : σ → R)
    (P : MvPolynomial σ R) : φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem w173497 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 2) R)
    (x z : R) : φ (MvPolynomial.eval ![x, z] P) = MvPolynomial.eval ![φ x, φ z] (MvPolynomial.map φ P) := by
  have h : (φ ∘ ![x, z]) = ![φ x, φ z] := by
    funext i
    fin_cases i <;> rfl
  rw [w846209, h]

private theorem w970786 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  rw [map_add (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R), map_natCast, map_one]

private theorem w997821 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : w977590 a N G) (φ : R →+* S) :
    w977590 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

private theorem w433610 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X])
    (m0 : R) (q : Fin 2) : w687699 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (w687699 G m0 q) := by
  fin_cases q
  · simp only [w687699, w118198, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [w687699]

private theorem w366139 {K : Type} [Field K] {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G)
    (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [w970786]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem w919156 {K : Type} [Field K] {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G)
    (i : ℕ) (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have h := Nat.lt_of_mul_lt_mul_left hi
  rw [w970786, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

private theorem w630794 (hr : w469290) {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : w977590 a N G) : (w818123 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) := by
  have hF : w042895 a N (w569867 G) := by
    have h := w997821 hG (algebraMap (𝓞 F) F)
    exact ⟨h.monic, h.deg, h.hom⟩
  have hres := w125007 hF (w366139 hF) (w919156 hF)
  have w428092 : v163401 (w569867 G) (derivative (w569867 G)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) (w818123 G (derivative G)) := by
    rw [hr _ _ _ G _ hG.monic, Polynomial.derivative_map]
    rfl
  rw [w428092] at hres
  intro m hm
  apply hres
  rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]

private theorem w196678 {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ} (hP : P.IsHomogeneous D)
    (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B) (g : Fin 2 → 𝓞 F)
    (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤ Real.log (D + 1) + B + D * L := by
  have w354342 : ∀ {y : 𝓞 F} {c : ℝ}, Real.log (max 1 (house (y : F))) ≤ c → house (y : F) ≤ Real.exp c := fun h =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)
  have w220495 : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have w795580 : m 0 + m 1 = D := by
      have h := hP (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
      simpa [Fin.sum_univ_two] using h
    have w262360 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => w354342 (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← w795580, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (w354342 (hB m)) ((house_mul_le _ _).trans ?_) (house_nonneg _)
      (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (w262360 0) _) (pow_le_pow_left₀ (house_nonneg _) (w262360 1) _)
      (pow_nonneg (house_nonneg _) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have hc : ((MvPolynomial.eval g P : 𝓞 F) : F) =
        ∑ m ∈ P.support, (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) := by
      rw [MvPolynomial.eval_eq']
      push_cast
      rfl
    rw [hc]
    unfold house
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum w220495).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w929793 hP) (by positivity)
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have w262360 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have h1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    exact one_le_mul_of_one_le_of_one_le h1
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp w262360)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) := Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end Lemmas

theorem w158539 {cr : ℕ → ℕ → ℕ → ℕ} (hr : w469290) (hs : w452964 cr) : w784077 (w712640 cr) := by
  intro a N d F _ _ hd w452882 m0 z E₃ Λ L hΛ hL w303042 w736285 w344235 w672386 w333658 hz2 hm0 hx0 w254759 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := w818123 w452882 (derivative w452882) with hR
  have hRh : R.IsHomogeneous D := w630794 hr w736285
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative w452882).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
    intro i m
    rw [w970786, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hc : ((((i : 𝓞 F) + 1) * (w452882.coeff (i + 1)).coeff m : 𝓞 F) : F) =
          (((i + 1 : ℕ) : ℤ) : F) * (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F) := by
        push_cast
        rfl
      have hk : house ((((i + 1 : ℕ) : ℤ) : F)) = (i : ℝ) + 1 := by
        rw [house_intCast]
        push_cast
        exact abs_of_nonneg (by positivity)
      have h1 := house_mul_le ((((i + 1 : ℕ) : ℤ) : F)) (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F)
      rw [hk] at h1
      have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hmax : max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F))) ≤
          ((i : ℝ) + 1) * max 1 (house (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F)) :=
        max_le (one_le_mul_of_one_le_of_one_le hi1 (le_max_left _ _))
          (h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      have w463900 : Real.log ((i : ℝ) + 1) ≤ N := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
        have w999028 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith
      rw [hc]
      calc Real.log (max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F))))
          ≤ Real.log (((i : ℝ) + 1) * max 1 (house (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_le_log (by positivity) hmax
        _ = Real.log ((i : ℝ) + 1) + Real.log (max 1 (house (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ Λ + N := by linarith [w344235 (i + 1) m]
    · have hz : (w452882.coeff (i + 1)).coeff m = 0 := by
        rw [coeff_eq_zero_of_natDegree_lt (by rw [w736285.deg]; omega)]
        simp
      rw [hz, mul_zero]
      have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0 := by
        have := v896959.w554188 (F := F) (c := 0) (by norm_num)
        have h2 : house ((0 : 𝓞 F) : F) = 0 := by
          have := house_intCast (K := F) 0
          simpa using this
        rw [h2, max_eq_left zero_le_one, Real.log_one]
      linarith
  have w153061 : (derivative w452882).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by rw [w736285.deg]; omega)
  have w237123 : ∀ i, ((derivative w452882).coeff i).totalDegree ≤ a * N := by
    intro i
    rw [w970786]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    by_cases hi : i + 1 ≤ N
    · by_cases h0 : w452882.coeff (i + 1) = 0
      · simp [h0]
      · rw [(w736285.hom (i + 1) hi).totalDegree h0]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [w736285.deg]; omega)]
      simp
  have w797648 := hs a N d F hd w452882 (derivative w452882) (Λ + N) (by positivity) w736285 w153061 w237123
    (fun i m => (w344235 i m).trans (by linarith)) hH
  have w256924 : v163401 (w569867 w452882) (derivative (w569867 w452882)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (hr _ _ _ w452882 _ w736285.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with w367731
  have w515544 : r1 ≠ 0 := by
    intro h
    apply w254759
    rw [w256924]
    have := w173497 (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h, map_zero, map_one] at this
    exact this.symm
  have w739088 : r2 ≠ 0 := by
    intro h
    apply hxz
    rw [w256924]
    have := w173497 (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← w367731, h, map_zero] at this
    exact this.symm
  have w260390 : ∀ u : 𝓞 F, u ≠ 0 → Algebra.norm ℤ u ≠ 0 := fun u hu => Algebra.norm_ne_zero_iff.2 hu
  refine ⟨E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), ?_,
    dvd_mul_right _ _, ?_, ?_⟩
  · exact mul_ne_zero w303042 (mul_ne_zero (w260390 _ hx0) (mul_ne_zero (w260390 _ hm0)
      (mul_ne_zero (w260390 _ w515544) (w260390 _ w739088))))
  ·
    have hnorm : ∀ u : 𝓞 F, v023688 (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) := by
      intro u
      have := v896959.w047811 u
      rw [hd] at this
      exact this
    have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + (Λ + N)) := w797648
    have w296830 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 2 := by
      intro i
      fin_cases i
      · have := v896959.w554188 (F := F) (c := 0) (by norm_num)
        simp only [Int.cast_zero] at this
        exact this
      · have := v896959.w554188 (F := F) (c := 1) (by norm_num)
        simp only [Int.cast_one] at this
        exact this
    have w559260 : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ L := by
      intro i
      fin_cases i
      · exact w333658
      · exact hz2
    have e1 := hnorm (z 0)
    have e2 := hnorm m0
    have w694113 := hnorm r1
    have w033666 := hnorm r2
    have w207706 := w196678 hRh hB ![0, 1] w296830
    have w816711 := w196678 hRh hB ![z 0, z 2] w559260
    have w727569 : Real.log ((D : ℝ) + 1) ≤ D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)
      linarith
    have w348618 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have g1 : (d : ℝ) * Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ d * L := mul_le_mul_of_nonneg_left w333658 w579870
    have g2 : (d : ℝ) * Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ d * Λ := mul_le_mul_of_nonneg_left w672386 w579870
    have w731638 : (d : ℝ) * Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤
        d * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) := by
      refine mul_le_mul_of_nonneg_left (w207706.trans ?_) w579870
      linarith
    have w969539 : (d : ℝ) * Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤
        d * (D + cr a N d * (1 + (Λ + N)) + D * L) := by
      refine mul_le_mul_of_nonneg_left (w816711.trans ?_) w579870
      linarith
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w348618 hL) w579870
    have s2 : (d : ℝ) * (cr a N d * (1 + (Λ + N))) ≤ d * (cr a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) w579870
      nlinarith
    have hsplit : v023688 (E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))) ≤
        v023688 E₃ + (v023688 (Algebra.norm ℤ (z 0)) + (v023688 (Algebra.norm ℤ m0) + (v023688 (Algebra.norm ℤ r1) +
          v023688 (Algebra.norm ℤ r2)))) := by
      have w456038 := v896959.w291279 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))
      have w475049 := v896959.w291279 (Algebra.norm ℤ (z 0)) (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))
      have w303567 := v896959.w291279 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)
      have w824431 := v896959.w291279 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)
      linarith
    have w377287 : ((w712640 cr a N d : ℕ) : ℝ) = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := by
      have h : w712640 cr a N d = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := rfl
      rw [h]
      push_cast
      ring
    rw [w377287]
    have t1 : 0 ≤ (d : ℝ) * D * Λ := mul_nonneg (mul_nonneg w579870 hD0) hΛ
    have t2 : 0 ≤ (d : ℝ) * L := mul_nonneg w579870 hL
    have hsum := add_le_add (e1.trans g1) (add_le_add (e2.trans g2) (add_le_add (w694113.trans w731638) (w033666.trans w969539)))
    have hfin : (d : ℝ) * L + ((d : ℝ) * Λ + ((d : ℝ) * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) +
        (d : ℝ) * (D + cr a N d * (1 + (Λ + N)) + D * L))) ≤
        d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L := by
      nlinarith [t1, t2, s1, s2, w579870]
    linarith [hsplit, hsum, hfin]
  · intro p _ σ w772245
    haveI : Nontrivial (WittVector p (w702044 p)) := (w933866 : WittVector p (w702044 p) →+* w702044 p).domain_nontrivial
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣
        E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) →
        w933866 (σ u) ≠ 0 :=
      fun u hu => w165927 σ u fun h => w772245 (h.trans hu)
    have w418967 : v163401 (w200149 σ w452882) (derivative (w200149 σ w452882)) = MvPolynomial.map (w933866.comp σ) R := by
      have he : w200149 σ w452882 = w452882.map (MvPolynomial.map (w933866.comp σ)) := by
        rw [w200149, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (hr _ _ _ w452882 _ w736285.monic).symm
    refine ⟨w997821 w736285 σ, ?_, ?_, hnd _ ?_, hnd _ ?_, fun q => ?_⟩
    · rw [w418967]
      have := w173497 (w933866.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact hnd r1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_right _ _) _) _) _)
    · rw [w418967]
      intro h
      exact hnd r2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_left _ _) _) _) _) ((w173497 (w933866.comp σ) R (z 0) (z 2)).trans h)
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    · rw [w433610]
      have := w846209 σ z (w687699 w452882 m0 q)
      rw [hrel q, map_zero] at this
      exact this.symm

end w439130.D
