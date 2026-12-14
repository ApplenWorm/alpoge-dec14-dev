import P.M63155
import P.M68459
import P.M12005
import P.M48609
import P.M44545
import P.M89004
import P.M67484

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959
open w357961.w080701 (w702044)

private theorem w442723 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := by
  unfold w168457
  have hx : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc house ((x : F) * y) ≤ house (x : F) * house (y : F) := house_mul_le _ _
    _ ≤ max 1 (house (x : F)) * max 1 (house (y : F)) :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity)

private theorem w097308 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : w450743 a N 1 ≤ w916409 a N := by
  set s := a + N + 2 with hs
  have w407511 : 5 ≤ s := by omega
  have h1 : N + 1 ≤ s := by omega
  have h2 : a * N + 1 ≤ s ^ 2 := by nlinarith
  have h3 : N - 1 + 1 ≤ s := by omega
  have hR : (3 * N + 1) * (3 * a * N + 1) + w561450 a N ≤ 14 * s ^ 3 := by
    unfold w561450; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hS : (2 * N + 1) * (2 * a * N + 1) + w843190 a N ≤ 6 * s ^ 3 := by
    unfold w843190; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hC : w392837 a N ≤ 64 * s ^ 14 := by
    unfold w392837
    calc 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 ≤ 64 * s ^ 6 * (s ^ 2) ^ 4 := by gcongr
      _ = 64 * s ^ 14 := by ring
  have w874173 : 14 * s ^ 3 + 3 ≤ s ^ 14 := by
    have : 15 * s ^ 3 ≤ s ^ 11 * s ^ 3 := Nat.mul_le_mul_right _ (by
      calc 15 ≤ 5 ^ 11 := by norm_num
        _ ≤ s ^ 11 := Nat.pow_le_pow_left w407511 11)
    have : 3 ≤ s ^ 3 := by nlinarith [Nat.pow_le_pow_left w407511 3]
    calc 14 * s ^ 3 + 3 ≤ 15 * s ^ 3 := by omega
      _ ≤ s ^ 11 * s ^ 3 := by assumption
      _ = s ^ 14 := by ring
  have w550863 : 1300 ≤ s ^ 7 := (by norm_num : 1300 ≤ 5 ^ 7).trans (Nat.pow_le_pow_left w407511 7)
  unfold w450743 w916409
  rw [← hs]
  calc 1 * ((3 * N + 1) * (3 * a * N + 1) + w561450 a N) *
          (w392837 a N + (3 * N + 1) * (3 * a * N + 1) + w561450 a N + 3) +
        1 * ((2 * N + 1) * (2 * a * N + 1) + w843190 a N) *
          (w392837 a N + (2 * N + 1) * (2 * a * N + 1) + w843190 a N + 3)
      ≤ 1 * (14 * s ^ 3) * (64 * s ^ 14 + 14 * s ^ 3 + 3) + 1 * (6 * s ^ 3) * (64 * s ^ 14 + 6 * s ^ 3 + 3) := by
        have e1 : w392837 a N + (3 * N + 1) * (3 * a * N + 1) + w561450 a N + 3 ≤
            64 * s ^ 14 + 14 * s ^ 3 + 3 := by omega
        have e2 : w392837 a N + (2 * N + 1) * (2 * a * N + 1) + w843190 a N + 3 ≤
            64 * s ^ 14 + 6 * s ^ 3 + 3 := by omega
        gcongr
    _ ≤ 1 * (14 * s ^ 3) * (65 * s ^ 14) + 1 * (6 * s ^ 3) * (65 * s ^ 14) := by gcongr <;> omega
    _ = 1300 * s ^ 17 := by ring
    _ ≤ s ^ 7 * s ^ 17 := Nat.mul_le_mul_right _ w550863
    _ = s ^ 24 := by ring

private theorem w000297 {a N : ℕ} (ha : 1 ≤ a) : N ≤ w117922 a N := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold w117922
  nlinarith

theorem w695798 : w883033 w916409 := by
  have h0 := w198499
  have hp := w133196
  intro a N F _ _ w452882 α₁ β₁ w359168 Λ hD
  have hΛ := hD.nonneg
  have w736285 := hD.form
  have w166841 := hD.data
  have w344235 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hD.size
  have hN1 : 1 ≤ N := by have := w166841.N2; omega
  have hC : 1 ≤ w392837 a N := Nat.succ_le_of_lt (by unfold w392837; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (w392837 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ w392837 a N); linarith
  obtain ⟨w628797, w201918⟩ := w881104 a N F w452882 Λ hΛ w736285 w344235
  obtain ⟨w126865, w683021, w533960, w625679⟩ := w856141 F _ _ (w343343 a N (w710569 w452882)) _ hl w628797
  obtain ⟨w334846, w352820, w517069, w842186⟩ := w856141 F _ _ (w477402 a N (w710569 w452882)) _ hl w201918
  have w540018 : w042895 a N (w569867 w452882) := w736285.w096168 (algebraMap (𝓞 F) F)
  have w927910 : (w710569 w452882).map (mapRingHom (algebraMap (𝓞 F) F)) = w308761 (w569867 w452882) := (w628651 _ w452882).symm
  obtain ⟨w118301, w484146, hbF, -⟩ := w374725 w540018
  have w653777 := w111506 (algebraMap F (AlgebraicClosure F)) w540018
  have w216109 := w533651 w653777 w166841.w403806
  have w732497 : w308761 ((w569867 w452882).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (w308761 (w569867 w452882)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := w628651 _ _
  rw [w732497] at w216109
  obtain ⟨w367873, w638925⟩ := h0 w693549 F N (w308761 (w569867 w452882)) w118301 w484146 hN1 w216109
  obtain ⟨w254865, -, w328797, -⟩ := w560150 a N (𝓞 F) (w710569 w452882) F (algebraMap (𝓞 F) F) hN1 (by rw [w927910]; exact hbF)
  rw [w927910] at w254865 w328797
  have w407006 := w254865 fun u w hu _ hR => w367873 u w hu.1 hR
  have w315194 := w328797 fun x y _ hy hxy => w638925 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨w126865 * w334846, mul_ne_zero w683021 w352820, ?_, ?_⟩
  · have w595790 := w692637 1 ((3 * N + 1) * (3 * a * N + 1)) (w561450 a N) _ Λ hΛ hC
    have w826752 := w692637 1 ((2 * N + 1) * (2 * a * N + 1)) (w843190 a N) _ Λ hΛ hC
    rw [Nat.cast_one, one_mul] at w595790 w826752
    calc w168457 (w126865 * w334846) ≤ w168457 w126865 + w168457 w334846 := w442723 _ _
      _ ≤ _ := add_le_add (w533960.trans w595790) (w517069.trans w826752)
      _ = (w450743 a N 1 : ℝ) * (1 + Λ) := by unfold w450743; push_cast; ring
      _ ≤ (w916409 a N : ℝ) * (1 + Λ) := by
        gcongr
        exact w097308 w166841.a1 w166841.N2
  · intro p _ σ hu hkp
    have w152082 : ∀ E : 𝓞 F, IsUnit (σ E) → (w933866.comp σ) E ≠ 0 := fun E hE =>
      (hE.map w933866).ne_zero
    have rR := w625679 (w702044 p) (w933866.comp σ) (w152082 w126865 (isUnit_of_mul_isUnit_left (by rwa [← map_mul])))
    have w810203 := w842186 (w702044 p) (w933866.comp σ) (w152082 w334846 (isUnit_of_mul_isUnit_right (by rwa [← map_mul])))
    have w057110 : w042895 a N (w200149 σ w452882) := by rw [w050614]; exact w736285.w096168 _
    have w268925 : (w710569 w452882).map (mapRingHom (w933866.comp σ)) = w308761 (w200149 σ w452882) := by
      rw [w050614]; exact (w628651 _ w452882).symm
    obtain ⟨-, hnp, w539633, hwp⟩ := w374725 w057110
    obtain ⟨-, w378348, -, w286958⟩ := w560150 a N (𝓞 F) (w710569 w452882) (w702044 p) (w933866.comp σ) hN1 (by rw [w268925]; exact w539633)
    rw [w268925] at w378348 w286958
    have w291740 : N < p := lt_of_le_of_lt (w000297 w166841.a1) hkp
    by_contra hni
    rw [w057110.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, w029106, hg0⟩ := hni fun h1 => by
      have := w057110.deg; rw [h1, natDegree_one] at this; omega
    have hfac : w308761 (w200149 σ w452882) = w308761 f * w308761 g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨w229887, w869464⟩ := hp w202688 (w702044 p) p a N _ (w308761 f) (w308761 g) hfac (hf.map _) (hg.map _)
      (by unfold w308761; rw [hf.natDegree_map]; omega) (by unfold w308761; rw [hg.natDegree_map]; omega) hnp w291740 hwp
    rcases w869464 with ⟨u, w, hu, hw', hR, w713276⟩ | ⟨x, y, hx, hy, hxy, w713276⟩
    · have := w378348 w229887 u w hu hw' hR w713276; omega
    · have := w286958 x y hx hy hxy w713276; omega

end w439130.w906888
