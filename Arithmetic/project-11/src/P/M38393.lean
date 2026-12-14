import P.M27105
import P.M93981

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w439130 w439130.D w357961.w560388.w846893
open w357961.w080701 (w702044)

def w712640 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section

variable {F : Type} [Field F] [NumberField F]

private theorem w929793 {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have w795580 : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := w795580 m hm
          omega
        · have h1 := w795580 m hm
          have h2 := w795580 m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem w165927 {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (w702044 p)) (u : 𝓞 F) (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    w186276 (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, w573381⟩ := w911032 u
  have h1 := congrArg (w186276.comp σ) w573381
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (w702044 p) p _).1 h1)

private theorem w997821 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : w603371 a N G) (φ : R →+* S) :
    w603371 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  w607557 i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.w607557 i hi).map φ

private theorem w433610 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    w611698 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (w611698 G m0
        q) := by
  fin_cases q
  · simp only [w611698, w263850, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [w611698]

private theorem w196678 {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have w262360 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have w220495 : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have w795580 : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have w977443 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => w267072 (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← w795580, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (w267072 (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (w977443 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (w977443 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (w605448 _ _ w220495).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w929793 hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp w262360)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end

theorem w791861 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ
      → 0 ≤ L → E₃ ≠ 0 →
      w603371 a N w452882 → (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
        L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (v163401 (w569867 w452882) (derivative
        (w569867 w452882))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (w611698 w452882 m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ w439130.v023688 E ≤ w439130.v023688 E₃ + (w712640 w579948) a N d * (1
          + Λ) + 2 *
        d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ E →
          w603371 a N (w452882.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1] (v163401 (w200149 σ w452882) (derivative (w200149 σ w452882))) ≠ 0 ∧
          MvPolynomial.eval ![w186276 (σ (z 0)), w186276 (σ (z 2))] (v163401 (w200149 σ w452882)
              (derivative
            (w200149 σ w452882))) ≠ 0 ∧
          w186276 (σ (z 0)) ≠ 0 ∧ w186276 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (w611698 (w452882.map (MvPolynomial.map σ)) (σ m0) q) = 0
            := by
  intro a N d F _ _ hd w452882 m0 z E₃ Λ L hΛ hL w303042 w736285 w344235 w672386 w333658 hz2 hm0 hx0 w254759 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := w357832 w452882 (derivative w452882)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have w256924 : v163401 (w569867 w452882) (derivative (w569867 w452882)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (w262859 _ _ _ w452882 _ w736285.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (w256924 ▸ w560924 (w173215 w736285))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative w452882).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [w970786, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have w999028 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (w452882.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [w133091 (((i : 𝓞            F) + 1 : 𝓞 F) : F)
        (((w452882.coeff (i + 1)).coeff m : 𝓞 F) : F),
        w713205                             (F := F) i, w344235 (i + 1) m]
    · have h0 : w452882.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [w736285.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        w432915]
      positivity
  have w237123 : ∀ i, ((derivative w452882).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative w452882).coeff i = 0
    · simp [h0]
    · rw [(w710145 w736285 i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      w579948 a N d * (1 + (Λ + N)) :=
    w196766 a N d F hd w452882 (derivative w452882) (Λ + N) (by positivity) w736285
      ((natDegree_derivative_le _).trans (by rw [w736285.natDegree_eq]; omega)) w237123
      (fun i m => (w344235 i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have w483853 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (v163401 (w569867 w452882) (derivative (w569867 w452882))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [w256924, MvPolynomial.map_eval]
  have w515544 : r1 ≠ 0 := fun h => w254759 <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp, w483853]
    exact (map_eq_zero_iff _ hinj).2 h
  have w739088 : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, w483853]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨w303042, hx0, hm0, w515544, w739088⟩
  ·
    have hnorm : ∀ u : 𝓞 F, w439130.v023688 (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ w580970 u
    have w207706 := w196678 hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [w016771, w171628]
    have w816711 := w196678 hRh hB ![z 0, z 2] fun i => by fin_cases i <;> assumption
    have w727569 : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have w348618 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ w579948 a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : w439130.v023688 E ≤ w439130.v023688 E₃ + (w439130.v023688 (Algebra.norm ℤ (z 0)) + (w439130.v023688 (Algebra.norm
        ℤ m0) +
        (w439130.v023688 (Algebra.norm ℤ r1) + w439130.v023688 (Algebra.norm ℤ r2)))) := by
      linarith [w939210 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), w939210 (Algebra.norm ℤ (z 0))
        (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        w939210 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        w939210 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have w377287 : ((w712640 w579948 a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (w579948 a N d * (N + 1))) := by
      simp only [w712640, hD]
      push_cast
      ring
    rw [w377287]
    have g1 := mul_le_mul_of_nonneg_left w333658 w579870
    have g2 := mul_le_mul_of_nonneg_left w672386 w579870
    have w731638 := mul_le_mul_of_nonneg_left w207706 w579870
    have w969539 := mul_le_mul_of_nonneg_left w816711 w579870
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w348618 hL) w579870
    have s2 : (d : ℝ) * (w579948 a N d * (1 + (Λ + N))) ≤
        d * (w579948 a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) w579870
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left w727569 w579870
    have w823203 : 0 ≤ (d : ℝ) * L := by positivity
    have w748634 : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have w874698 : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ w772245
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → w186276 (σ u) ≠ 0 :=
      fun u hu => w165927 σ u fun h => w772245 (h.trans hu)
    have w418967 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (w186276.comp σ ∘ g)
        (v163401 (w200149 σ w452882) (derivative (w200149 σ w452882))) =
        w186276.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [w050614, Polynomial.derivative_map]
      change MvPolynomial.eval _ (w357832 _ _) = _
      rw [← w262859 _ _ _ w452882 _ w736285.monic, MvPolynomial.map_eval]
    have w590678 : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have w330795 : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨w997821 w736285 σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : w702044 p), 1] = w186276.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, w418967]
      exact hnd r1 w590678
    · rw [show ![w186276 (σ (z 0)), w186276 (σ (z 2))] = w186276.comp σ ∘ ![z 0, z
        2] by
        ext i; fin_cases i <;> rfl, w418967]
      exact hnd r2 w330795
    · have h := MvPolynomial.map_eval σ z (w611698 w452882 m0 q)
      rw [hrel q, map_zero] at h
      rw [w433610]
      exact h.symm

end w403962.w897473
