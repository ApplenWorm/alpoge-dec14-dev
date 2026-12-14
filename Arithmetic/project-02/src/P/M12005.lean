import P.M25665
import P.M83573
import P.M10989

noncomputable section
namespace w439130.D
open NumberField Polynomial w357961
open w357961.w080701 (w702044)

def w450743 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + w561450 a N) *
      (w392837 a N + (3 * N + 1) * (3 * a * N + 1) + w561450 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + w843190 a N) *
      (w392837 a N + (2 * N + 1) * (2 * a * N + 1) + w843190 a N + 3)

theorem w628651 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    w710569 (G.map (MvPolynomial.map φ)) = (w710569 G).map (mapRingHom φ) := by
  unfold w710569
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

theorem w374725 {K : Type} [Field K] {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    (w308761 G).Monic ∧ (w308761 G).natDegree = N ∧ w759515 N (a * N) (w308761 G) ∧ w654877 a (a * N : ℕ) (w308761 G) := by
  have hc : ∀ i, (w308761 G).coeff i ≠ 0 → i ≤ N ∧ ((w308761 G).coeff i).natDegree ≤ a * (N - i) := by
    intro i hi
    have w999028 : i ≤ N := by
      by_contra h
      exact hi (coeff_eq_zero_of_natDegree_lt (by rw [w476420 hG]; omega))
    exact ⟨w999028, by rw [w401135]; exact w588331 (hG.hom i w999028)⟩
  refine ⟨w284608 hG, w476420 hG, ⟨(w476420 hG).le, fun i => ?_⟩, fun i hi => ?_⟩
  · by_cases h : (w308761 G).coeff i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hc i h
      exact h2.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · obtain ⟨h1, h2⟩ := hc i hi
    have : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel h1]
    have h3 : ((w308761 G).coeff i).natDegree + a * i ≤ a * N := by omega
    exact_mod_cast h3

theorem w937131 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ w040448 a N d := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold w040448 w117922
  nlinarith

theorem w692637 (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have hd : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) + n) := by positivity
  have h3 : (2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1) ≤ ((C : ℝ) + m + n + 3) * (1 + Λ) := by
    have : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
    nlinarith
  push_cast
  calc (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1))
      ≤ (d : ℝ) * ((m : ℝ) + n) * (((C : ℝ) + m + n + 3) * (1 + Λ)) := mul_le_mul_of_nonneg_left h3 hd
    _ = _ := by ring

theorem w111506 {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    w042895 a N (G.map (MvPolynomial.map f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by rw [Polynomial.coeff_map]; exact (hG.hom i hi).map f

theorem w563275 (hb : w694986) (hs : w382593) (hr : w026141) (hk : w932530) (hw : w958597) :
    w011742 w450743 := by
  have h0 := w198499
  have hp := w133196
  intro a N d F _ _ hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235
  have hN1 : 1 ≤ N := by have := w166841.N2; omega
  have hC : 1 ≤ w392837 a N := Nat.succ_le_of_lt (by unfold w392837; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (w392837 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ w392837 a N); linarith
  obtain ⟨w628797, w201918⟩ := hs a N F w452882 Λ hΛ w736285 w344235
  obtain ⟨w126865, w683021, w533960, w625679⟩ := hr d F hd _ _ (w343343 a N (w710569 w452882)) _ hl w628797
  obtain ⟨w334846, w352820, w517069, w842186⟩ := hr d F hd _ _ (w477402 a N (w710569 w452882)) _ hl w201918
  have w540018 : w042895 a N (w569867 w452882) := w736285.w096168 (algebraMap (𝓞 F) F)
  have w927910 : (w710569 w452882).map (mapRingHom (algebraMap (𝓞 F) F)) = w308761 (w569867 w452882) := (w628651 _ w452882).symm
  obtain ⟨w118301, w484146, hbF, -⟩ := w374725 w540018
  have w653777 := w111506 (algebraMap F (AlgebraicClosure F)) w540018
  have w216109 := w533651 w653777 w166841.w403806
  have w732497 : w308761 ((w569867 w452882).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (w308761 (w569867 w452882)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := w628651 _ _
  rw [w732497] at w216109
  obtain ⟨w367873, w638925⟩ := h0 hk F N (w308761 (w569867 w452882)) w118301 w484146 hN1 w216109
  obtain ⟨w254865, -, w328797, -⟩ := hb a N (𝓞 F) (w710569 w452882) F (algebraMap (𝓞 F) F) hN1 (by rw [w927910]; exact hbF)
  rw [w927910] at w254865 w328797
  have w407006 := w254865 fun u w hu _ hR => w367873 u w hu.1 hR
  have w315194 := w328797 fun x y _ hy hxy => w638925 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨w126865 * w334846, mul_ne_zero w683021 w352820, ?_, ?_⟩
  · calc v023688 (w126865 * w334846) ≤ v023688 w126865 + v023688 w334846 := v896959.w291279 _ _
      _ ≤ _ := add_le_add (w533960.trans (w692637 _ _ _ _ Λ hΛ hC)) (w517069.trans (w692637 _ _ _ _ Λ hΛ hC))
      _ = (w450743 a N d : ℝ) * (1 + Λ) := by unfold w450743; push_cast; ring
  · intro p _ σ w772245 hkp
    have w152082 : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : w702044 p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (w702044 p) p E).mp h)
    have rR := w625679 (w702044 p) (w933866.comp σ) (w152082 w126865 fun h => w772245 (dvd_mul_of_dvd_left h w334846))
    have w810203 := w842186 (w702044 p) (w933866.comp σ) (w152082 w334846 fun h => w772245 (dvd_mul_of_dvd_right h w126865))
    have w057110 : w042895 a N (w200149 σ w452882) := by rw [w050614]; exact w736285.w096168 _
    have w268925 : (w710569 w452882).map (mapRingHom (w933866.comp σ)) = w308761 (w200149 σ w452882) := by
      rw [w050614]; exact (w628651 _ w452882).symm
    obtain ⟨-, hnp, w539633, hwp⟩ := w374725 w057110
    obtain ⟨-, w378348, -, w286958⟩ := hb a N (𝓞 F) (w710569 w452882) (w702044 p) (w933866.comp σ) hN1 (by rw [w268925]; exact w539633)
    rw [w268925] at w378348 w286958
    have w291740 : N < p := lt_of_le_of_lt (w937131 w166841.a1) hkp
    by_contra hni
    rw [w057110.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, w029106, hg0⟩ := hni fun h1 => by
      have := w057110.deg; rw [h1, natDegree_one] at this; omega
    have hfac : w308761 (w200149 σ w452882) = w308761 f * w308761 g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨w229887, w869464⟩ := hp hw (w702044 p) p a N _ (w308761 f) (w308761 g) hfac (hf.map _) (hg.map _)
      (by unfold w308761; rw [hf.natDegree_map]; omega) (by unfold w308761; rw [hg.natDegree_map]; omega) hnp w291740 hwp
    rcases w869464 with ⟨u, w, hu, hw', hR, w713276⟩ | ⟨x, y, hx, hy, hxy, w713276⟩
    · have := w378348 w229887 u w hu hw' hR w713276; omega
    · have := w286958 x y hx hy hxy w713276; omega

end w439130.D
