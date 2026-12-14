import P.M63155
import P.M68459
import P.M82513
import P.M17239
import P.M46060

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959
open w357961.w080701 (w702044)

private theorem w475206 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem w077731 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (w702044 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    w200149 σ G = G.map (MvPolynomial.map (w933866.comp σ)) := by
  rw [w200149, Polynomial.map_map]
  congr 1
  ext <;> simp

private theorem w454880 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w977590 a N G) (i : ℕ) : ((derivative G).coeff i).totalDegree ≤ a * N := by
  rw [Polynomial.coeff_derivative]
  have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
  rw [hc]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact hG.w145695 (i + 1)

private theorem w558348 {a N e D : ℕ} (he : N * (a * N - 1) = e) (hD : N * (a * (N - 1)) = D) {Λ Q L l x₁ x₂ : ℝ}
    (hΛ : 0 ≤ Λ) (hQ : Q = (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ))
    (hL : L = 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)) (hl : l = N * (N + 2) * (Q + L))
    (w813480 : x₁ ≤ (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) * (l + Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1)))
    (w727542 : x₂ ≤ (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (l + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1))) :
    x₁ + x₂ ≤ (w124985 a N : ℝ) * (1 + Λ) := by
  have w262360 : 0 ≤ L := by rw [hL]; positivity
  have w308160 : 0 ≤ l := by rw [hl, hQ]; positivity
  set X : ℕ := a + N + 2 with hX
  set Y : ℝ := (X : ℝ) with hY
  set W : ℝ := 1 + Λ with hW
  have w537358 : 1 ≤ W := by linarith
  have w594193 : (2 : ℝ) ≤ Y := by rw [hY]; exact_mod_cast (show 2 ≤ X by omega)
  have w722820 : (1 : ℝ) ≤ Y := by linarith
  have hN1 : N + 1 ≤ X := by omega
  have hN2 : N + 2 ≤ X := by omega
  have haN : a * N + 1 ≤ X ^ 2 := by nlinarith
  have w216735 : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X ^ 6 := by
    calc (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X * X * (X ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
      _ = X ^ 6 := by ring
  have hNX : N * (N + 2) ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hN2
  have w562137 : a * N + N + a + 4 ≤ X ^ 2 := by nlinarith
  have w378356 : e + D ≤ 2 * X ^ 3 := by
    rw [← he, ← hD]
    calc N * (a * N - 1) + N * (a * (N - 1)) ≤ X * (X * X) + X * (X * X) :=
          add_le_add (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))))
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = 2 * X ^ 3 := by ring
  have w941570 : Q ≤ Y ^ 6 := by rw [hQ, hY]; exact_mod_cast w216735
  have w381300 : (N : ℝ) * (N + 2) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hNX
  have w797787 : ((a * N + N + a + 4 : ℕ) : ℝ) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast w562137
  have hsY : ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) ≤ 4 * Y ^ 3 := by
    have : ((e + D : ℕ) : ℝ) ≤ 2 * Y ^ 3 := by rw [hY]; exact_mod_cast w378356
    linarith
  have w625366 : 1 ≤ Y ^ 3 := one_le_pow₀ w722820
  have w536333 : 1 ≤ Y ^ 6 := one_le_pow₀ w722820
  have w471366 : Y ^ 2 ≤ Y ^ 6 := pow_le_pow_right₀ w722820 (by norm_num)
  have w384043 : (4 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w594193 5)
  have w200670 : 4 * Y ^ 3 ≤ Y ^ 8 := by
    calc 4 * Y ^ 3 ≤ Y ^ 5 * Y ^ 3 := mul_le_mul_of_nonneg_right w384043 (by positivity)
      _ = Y ^ 8 := by ring
  set u : ℝ := Y ^ 8 * W with hu
  have hu0 : 0 ≤ u := by positivity
  have w277458 : Y ^ 8 ≤ u := le_mul_of_one_le_right (by positivity) w537358
  have w307765 : 0 ≤ Q := by rw [hQ]; positivity
  have hlu : l ≤ 3 * u := by
    have w890737 := mul_le_mul_of_nonneg_right w536333 hΛ
    have w928854 : Q + L ≤ 3 * Y ^ 6 * W := by rw [hL, hW]; nlinarith
    calc l = N * (N + 2) * (Q + L) := hl
      _ ≤ Y ^ 2 * (3 * Y ^ 6 * W) := mul_le_mul w381300 w928854 (add_nonneg w307765 w262360) (by positivity)
      _ = 3 * u := by rw [hu]; ring
  have hs0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
  have w502370 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ u :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have w803151 : 0 ≤ Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
  have w203211 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    push_cast at h ⊢
    linarith
  have w588376 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
  have h1 : x₁ ≤ 4 * Y ^ 3 * (4 * u) :=
    w813480.trans (mul_le_mul hsY (by linarith) (add_nonneg w308160 w803151) (by positivity))
  have h2 : x₂ ≤ 2 * (4 * u) :=
    w727542.trans (mul_le_mul (by norm_num) (by linarith) (add_nonneg w308160 w588376) (by norm_num))
  have w955076 : (24 : ℝ) ≤ Y ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w594193 13)
  have w072291 : 16 * Y ^ 3 + 8 ≤ Y ^ 16 := by
    calc 16 * Y ^ 3 + 8 ≤ 24 * Y ^ 3 := by linarith
      _ ≤ Y ^ 13 * Y ^ 3 := mul_le_mul_of_nonneg_right w955076 (by positivity)
      _ = Y ^ 16 := by ring
  have hc : (w124985 a N : ℝ) = Y ^ 24 := by
    rw [hY, hX]
    unfold w124985
    exact Nat.cast_pow _ _
  calc x₁ + x₂ ≤ 4 * Y ^ 3 * (4 * u) + 2 * (4 * u) := add_le_add h1 h2
    _ = (16 * Y ^ 3 + 8) * u := by ring
    _ ≤ Y ^ 16 * u := mul_le_mul_of_nonneg_right w072291 hu0
    _ = (w124985 a N : ℝ) * W := by
      rw [hc, hu]
      ring

theorem w725244 : w870470 w124985 := by
  intro a N F _ _ w452882 α₁ β₁ w359168 Λ hI
  classical
  have hΛ : 0 ≤ Λ := hI.nonneg
  have w736285 : w977590 a N w452882 := hI.form
  have w344235 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hI.size
  have w254759 := hI.lead
  have w166841 := hI.data
  have w811571 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ := hI.small.1
  have w690522 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ := hI.small.2.1
  have w005232 : ∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤ Λ := hI.small.2.2
  have w337739 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have w837531 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (w818123 w452882 (derivative w452882)) =
      v163401 (w452882.map (MvPolynomial.map f)) (derivative (w452882.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [w190940 (𝓞 F) K f w452882 (derivative w452882) w736285.monic, Polynomial.derivative_map]
    rfl
  have w723234 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)) =
      v163401 (w452882.map (MvPolynomial.map f)) (w900527 (w452882.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f w359168)) := by
    intro K _ f
    rw [w190940 (𝓞 F) K f w452882 _ w736285.monic, w547681]
    rfl
  have w074095 := w837531 F (algebraMap (𝓞 F) F)
  have w866731 := w723234 F (algebraMap (𝓞 F) F)
  have w979463 := w560924 w166841.form
  have w796297 := w450414 w166841.form w166841.a1 w166841.w605702 (α₁ : F) (β₁ : F)
  rw [hD] at w979463
  rw [he] at w796297
  have w424659 : (w818123 w452882 (derivative w452882)).IsHomogeneous D :=
    w475206 w337739 (by rw [w074095]; exact w979463)
  have w861693 : (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)).IsHomogeneous e :=
    w475206 w337739 (by rw [w866731]; exact w796297)
  have w013128 : w359168.IsHomogeneous (a - 1) := w475206 w337739 w166841.w605702
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have w262360 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have w468168 : ∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := w344235 i m
    linarith
  have w625713 := w923093 (H := derivative w452882) w262360 w736285
    ((Polynomial.natDegree_derivative_le w452882).trans (by rw [w736285.deg]; omega))
    (w454880 w736285) w468168
    (fun i m => by have := w645323 w736285 hΛ w344235 i m; linarith)
  have w607915 := w923093 (H := w422144 w452882 α₁ β₁ w359168) w262360 w736285
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => w272433 w736285 hi.le)
    (fun i => (w523294 w736285 w166841.a1 w013128 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    w468168 (fun i m => by have := w041008 w736285 w166841.a1 w013128 hΛ w344235 w811571 w690522 w005232 i m; linarith)
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  set l : ℝ := N * (N + 2) * (Q + L) with hl
  have w308160 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((w295700 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := w898974 hP k
    rw [hm]
    exact hb m
  set A := w947286 e D (w295700 (w818123 w452882 (derivative w452882))) (w295700 (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)))
    with hA
  have w914168 : ∀ i j, w168457 (A i j) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, w947286, Matrix.of_apply, w845157, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ w424659 w625713 _
      · exact (w432915 (F := F)).trans_le w308160
    | right j =>
      simp only [hA, w947286, Matrix.of_apply, w845157, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ w861693 w607915 _
      · exact (w432915 (F := F)).trans_le w308160
  obtain ⟨E₁, w371426, w813480, w892445⟩ := w856141 F (e + D) (e + D) A l w308160 w914168
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (w295700 (w818123 w452882 (derivative w452882))).coeff D
    with hA₀
  obtain ⟨E₂, w463963, w727542, w206543⟩ := w856141 F 1 1 A₀ l w308160 (fun _ _ => hentry _ _ w424659 w625713 D)
  refine ⟨E₁ * E₂, mul_ne_zero w371426 w463963, ?_, ?_⟩
  · exact (w137405 E₁ E₂).trans (w558348 he hD hΛ rfl rfl rfl w813480 w727542)
  ·
    intro p _ σ w772245 _ h w420040 w004599
    set φp : 𝓞 F →+* w702044 p := w933866.comp σ with w136777
    have hu : IsUnit (φp (E₁ * E₂)) := w772245.map w933866
    rw [map_mul, IsUnit.mul_iff] at hu
    have w213534 : φp E₁ ≠ 0 := hu.1.ne_zero
    have w539727 : φp E₂ ≠ 0 := hu.2.ne_zero
    have w418967 := w077731 σ w452882
    have w874692 : MvPolynomial.map φp (w818123 w452882 (derivative w452882)) =
        v163401 (w200149 σ w452882) (derivative (w200149 σ w452882)) := by
      rw [w418967]
      exact w837531 (w702044 p) φp
    have w877308 : MvPolynomial.map φp (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)) = v163401 (w200149 σ w452882)
        (w900527 (w200149 σ w452882) (w933866 (σ α₁)) (w933866 (σ β₁)) (w359168.map (w933866.comp σ))) := by
      rw [w418967]
      exact w723234 (w702044 p) φp
    rw [← w874692] at w420040
    rw [← w877308] at w004599
    have w315597 := w424659.map φp
    have w603726 := w861693.map φp
    have w171603 : algebraMap (𝓞 F) F ((w295700 (w818123 w452882 (derivative w452882))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, w582037, w074095, ← w199869 w979463]
      exact w254759
    have w768116 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (w818123 w452882 (derivative w452882))) ≠ 0 := by
      rw [w199869 w315597, ← w582037, Polynomial.coeff_map]
      intro h0
      have hr := w206543 (w702044 p) φp w539727
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using w171603)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have w578897 := w826164 w315597 w768116 w420040
    have w742940 : w295700 (MvPolynomial.map φp (w818123 w452882 (derivative w452882))) ≠ 0 := by
      intro h0
      apply w768116
      rw [w199869 w315597, h0, Polynomial.coeff_zero]
    have hD1 := w257917 (e := e) ((w077864 _).trans w315597.totalDegree_le) w742940
      ((w077864 _).trans w603726.totalDegree_le) (map_dvd w295700 w420040) (map_dvd w295700 w004599)
    have w626069 : A.map φp = w947286 e D (w295700 (MvPolynomial.map φp (w818123 w452882 (derivative w452882))))
        (w295700 (MvPolynomial.map φp (w818123 w452882 (w422144 w452882 α₁ β₁ w359168)))) := by
      rw [hA, w845592, w582037, w582037]
    have hAF : A.map (algebraMap (𝓞 F) F) = w947286 e D
        (w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882))))
        (w295700 (v163401 (w569867 w452882) (w900527 (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, w845592, w582037, w582037, w074095, w866731]
    have hcF : (w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882)))).coeff D ≠ 0 := by
      rw [← w199869 w979463]
      exact w254759
    have w789391 : (w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((w077864 _).trans w979463.totalDegree_le) hcF
    have w169848 : w295700 (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have w750152 := w444649 (e := e) w789391 w169848 ((w077864 _).trans w796297.totalDegree_le)
    have hC := w598669 w979463 w796297 w166841.R w169848
    have hrank := w892445 (w702044 p) φp w213534
    rw [w626069, hAF] at hrank
    omega

end w439130.w906888
