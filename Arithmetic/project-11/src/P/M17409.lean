import P.M42691
import P.M21476
import P.M16247
import P.M27491

noncomputable section

namespace w403962.w897473

open NumberField Polynomial w357961 w439130 w439130.D
open w357961.w080701 (w702044)

def w450743 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + w051126 a N) *
      (w392837 a N + (3 * N + 1) * (3 * a * N + 1) + w051126 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + w896441 a N) *
      (w392837 a N + (2 * N + 1) * (2 * a * N + 1) + w896441 a N + 3)

private theorem w937131 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ w231904 a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold w231904 w427858
  nlinarith

private theorem w692637 (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

theorem w733023 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      w603371 a N w452882 → v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ w439130.v023688 E ≤ w450743 a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ E →
            w231904 a N d < p →
          Irreducible (w200149 σ w452882) := by
  intro a N d F _ _ hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 _ w344235
  have hN1 : 1 ≤ N := by have := w166841.N2; omega
  have hC : 1 ≤ w392837 a N := Nat.succ_le_of_lt (by unfold w392837; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (w392837 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ w392837 a N); linarith
  obtain ⟨w628797, w201918⟩ := w455717 a N F w452882 Λ hΛ w736285 w344235
  obtain ⟨w126865, w683021, w533960, w625679⟩ := w699356 d F hd _ _
    (w799781 a N (w899477 w452882)) _ hl w628797
  obtain ⟨w334846, w352820, w517069, w842186⟩ := w699356 d F hd _ _
    (w022470 a N (w899477 w452882)) _ hl w201918
  have w540018 : w042895 a N (w569867 w452882) := w337613 w736285 (algebraMap (𝓞 F) F)
  have w927910 : (w899477 w452882).map (mapRingHom (algebraMap (𝓞 F) F)) =
      w897473.w295700 (w569867 w452882) := (w135479 _ w452882).symm
  obtain ⟨w118301, w484146, hbF, -⟩ := w374725 w540018
  have hirr := w537833 (w111506 (algebraMap F (AlgebraicClosure F)) w540018)
      w166841.w403806
  rw [show w897473.w295700 _ = _ from w135479 _ _] at hirr
  obtain ⟨w367873, w638925⟩ := w083983 F N _ w118301 w484146 hN1 hirr
  obtain ⟨w254865, -, w328797, -⟩ := w385071 a N (𝓞 F) (w899477 w452882) F
    (algebraMap (𝓞 F) F) hN1 (by rw [w927910]; exact hbF)
  rw [w927910] at w254865 w328797
  have w407006 := w254865 fun u w hu _ hR => w367873 u w hu.1 hR
  have w315194 := w328797 fun x y _ hy hxy => w638925 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨w126865 * w334846, mul_ne_zero w683021 w352820, ?_, fun p _ σ w772245 hkp => ?_⟩
  · calc w439130.v023688 (w126865 * w334846) ≤ w439130.v023688 w126865 + w439130.v023688 w334846 := w939210 _ _
      _ ≤ _ := add_le_add (w533960.trans (w692637 _ _ _ _ Λ hΛ))
          (w517069.trans (w692637 _ _ _ _ Λ hΛ))
      _ = (w450743 a N d : ℝ) * (1 + Λ) := by unfold w450743; push_cast; ring
  have w152082 (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) : (E : w702044 p) ≠ 0 := fun h =>
    hE ((CharP.intCast_eq_zero_iff (w702044 p) p E).mp h)
  have rR := w625679 (w702044 p) (w186276.comp σ) (w152082 w126865 fun h => w772245 (dvd_mul_of_dvd_left h w334846))
  have w810203 := w842186 (w702044 p) (w186276.comp σ) (w152082 w334846 fun h => w772245 (dvd_mul_of_dvd_right h w126865))
  have w365541 : w042895 a N (w200149 σ w452882) := by rw [w050614]; exact w337613 w736285 _
  have w268925 : (w899477 w452882).map (mapRingHom (w186276.comp σ)) = w897473.w295700
      (w200149 σ w452882) := by
    rw [w050614]; exact (w135479 _ w452882).symm
  obtain ⟨-, hnp, w539633, hwp⟩ := w374725 w365541
  obtain ⟨-, w378348, -, w286958⟩ := w385071 a N (𝓞 F) (w899477 w452882) (w702044 p)
    (w186276.comp σ) hN1 (by rw [w268925]; exact w539633)
  rw [w268925] at w378348 w286958
  have w291740 : N < p := (w937131 w166841.a1).trans_lt hkp
  by_contra hni
  rw [w365541.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, w029106, hg0⟩ := hni fun h1 => by
    have := w365541.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨w579870, w869464⟩ := w837267 (w702044 p) p a N _ (w897473.w295700 f)
      (w897473.w295700 g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold w897473.w295700; rw [hf.natDegree_map]; omega)
    (by unfold w897473.w295700; rw [hg.natDegree_map]; omega)
    hnp w291740 hwp
  rcases w869464 with ⟨u, w, hu, hw, hR, w713276⟩ | ⟨x, y, hx, hy, hxy, w713276⟩
  · have := w378348 w579870 u w hu hw hR w713276; omega
  · have := w286958 x y hx hy hxy w713276; omega

def w639034 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem w658254 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      w603371 a N w452882 → v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ w439130.v023688 E ≤ (w639034 (w713290 w579948) w450743) a N d * (1 +
          Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ E →
            w231904 a N d < p →
          w037869 a N (w200149 σ w452882) (w186276 (σ α₁)) (w186276 (σ β₁)) (w359168.map
              (w186276.comp σ)) := by
  intro a N d F _ _ hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235 w811571 w690522 w005232
  obtain ⟨w349106, w109029, w060774, w605978⟩ :=
    w743438 a N d F hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235 w811571 w690522 w005232
  obtain ⟨Ei, w952469, w112169, w946415⟩ :=
    w733023 a N d F hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235
  refine ⟨w349106 * Ei, mul_ne_zero w109029 w952469, ?_, fun p _ σ w772245 hkp => ?_⟩
  · calc w439130.v023688 (w349106 * Ei) ≤ w439130.v023688 w349106 + w439130.v023688 Ei := w939210 _ _
      _ ≤ _ := add_le_add w060774 w112169
      _ = _ := by simp only [w639034, Nat.cast_add]; ring
  have w605702 : w359168.IsHomogeneous (a - 1) :=
    w366945 (IsFractionRing.injective (𝓞 F) F) w166841.w605702
  refine ⟨w166841.a1, w166841.N2, ?_, w605702.map _, w946415 p σ (fun h => w772245 (dvd_mul_of_dvd_right h w349106)) hkp,
    w605978 p σ (fun h => w772245 (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [w050614]
  exact w337613 w736285 _

end w403962.w897473
