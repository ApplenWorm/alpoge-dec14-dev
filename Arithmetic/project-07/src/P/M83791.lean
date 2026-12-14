module
public import P.M41089
public import P.M23130

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

def w023100 (g : ℕ) : ℕ := w627449 (w627449 g) * w627449 g * (g + 2)

section w075803
variable {F : Type} [Field F] [NumberField F]

private lemma w324144 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w948771 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma w034531 : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private lemma w392037 (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

private lemma w060849 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma w520024 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w731930 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [w731930] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma w229109 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [w948771]
  | succ n ih =>
    have h := w520024 (n : F) 1
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [w034531] at h
    push_cast
    linarith

private lemma w189626 (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ v319926 P := by
  have hnn : 0 ≤ v319926 P := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => w324144 _
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · unfold v319926
      calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun j _ => w324144 _) hj
        _ ≤ ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
              (fun i _ => Finset.sum_nonneg fun j _ => w324144 _) hi
    · rw [notMem_support_iff.mp hj, w948771]
      exact hnn
  · rw [notMem_support_iff.mp hi, coeff_zero, w948771]
    exact hnn

private lemma w356885 {x : F} {H : ℝ} (hx : ht x ≤ H) (k : ℕ) :
    ht (x * (k : F)) ≤ H + k :=
  (w060849 _ _).trans (add_le_add hx (w229109 k))

end w075803

section w991617
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, he⟩

private lemma w822614 {t y f : K} {g : ℕ} {H : ℝ} (h : v208099 F t y g H f) : v208099 F t y g H (-f) := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  refine ⟨-A, B, hB, ⟨by rw [natDegree_neg]; exact hA.1, fun i => ?_⟩, w259668,
    fun i j => ?_, w081617, ?_⟩
  · rw [coeff_neg, natDegree_neg]
    exact hA.2 i
  · rw [coeff_neg, coeff_neg, w392037]
    exact w318764 i j
  · rw [eval₂_neg, mul_neg, he]

private lemma w691421 {t y : K} {A : F[X][X]} {g : ℕ} {H : ℝ} (hA : w027929 A g)
    (w318764 : ∀ i j, ht ((A.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) :
    v208099 F t y g H (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
  refine ⟨A, 1, one_ne_zero, hA, by simp, w318764, fun j => ?_, by simp⟩
  rw [coeff_one]
  split_ifs
  · rw [w034531]; exact hH
  · rw [w948771]; exact hH

end w991617

section Differentiation
variable {F : Type} [Field F]

private def w578122 (P : F[X][X]) : F[X][X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (derivative (P.coeff i)) * X ^ i

private lemma w930784 (P : F[X][X]) (i : ℕ) :
    (w578122 P).coeff i = derivative (P.coeff i) := by
  unfold w578122
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]

private lemma w582914 {P : F[X][X]} {g : ℕ} (h : w027929 P g) :
    w027929 (w578122 P) g := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ?_⟩
  · rw [w930784, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hN), derivative_zero]
  · rw [w930784]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

private lemma w102493 {P : F[X][X]} {g : ℕ} (h : w027929 P g) :
    w027929 (derivative P) g := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

variable {K : Type} [Field K] [Algebra F K]

private lemma w102466 (D : Derivation F K K) {t : K} (y : K) (hD : D t = 1) (P : F[X][X]) :
    D (P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) =
      (w578122 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
        (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  have hdP : derivative P = ∑ a ∈ Finset.range (P.natDegree + 1),
      C (P.coeff a * (a : F[X])) * X ^ (a - 1) := by
    rw [derivative_apply, sum_over_range]
    intro n
    simp
  rw [hdP, eval₂_eq_sum_range, w578122, eval₂_finsetSum, eval₂_finsetSum, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Derivation.leibniz, Derivation.leibniz_pow,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD, map_mul, map_natCast,
    eval₂_natCast,
    smul_eq_mul, nsmul_eq_mul]
  ring

end Differentiation

section Separable
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma w719330 {P Q : F[X][X]} {t y : K} (hP : w887255 P t y)
    (hQ : Q ≠ 0) (w795580 : Q.natDegree < P.natDegree) :
    Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  let ψ : F[X] →+* F⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self F t⟩ : F⟮t⟯)).toRingHom
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ψ]
    · simp [ψ]
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra w713276
    apply hP.transcendental
    refine ⟨p, w713276, ?_⟩
    have := congrArg (algebraMap F⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, hcomp] at this
    simpa using this
  have hQ' : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).mpr hQ
  have w432456 : aeval y (Q.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  have hpos : 0 < finrank F⟮t⟯ K := hP.natDegree_eq ▸ hP.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hP.adjoin_eq
  have hfin : finrank F⟮t⟯ K = (minpoly F⟮t⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hle : (minpoly F⟮t⟯ y).natDegree ≤ (Q.map ψ).natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F⟮t⟯ y w432456) hQ'
  rw [natDegree_map_eq_of_injective hψ] at hle
  have := hP.natDegree_eq
  omega

end Separable

theorem w935378 (hinv : w469656) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}
    (hP : w887255 P t y) (hD : D t = 1) (w795580 : w027929 P g) (hH : v319926 P ≤ H) :
    v208099 F t y (w023100 g) (w023100 g * (1 + H)) (D y) := by
  have w639332 : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := fun i j =>
    (w189626 P i j).trans hH
  have w152520 : 0 ≤ H := (w324144 _).trans (w639332 0 0)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w378371 : ∀ i j, ht (((w578122 P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [w930784, coeff_derivative]
    by_cases hj : j + 1 ≤ g
    · have h := w356885 (w639332 i (j + 1)) (j + 1)
      push_cast at h
      have : ((j : ℝ) + 1) ≤ g := by exact_mod_cast hj
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt ((w795580.2 i).trans_lt (by omega)), zero_mul, w948771]
      linarith
  have w211699 : ∀ i j, ht (((derivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp, coeff_mul_C]
    by_cases hi : i + 1 ≤ g
    · have h := w356885 (w639332 (i + 1) j) (i + 1)
      push_cast at h
      have : ((i : ℝ) + 1) ≤ g := by exact_mod_cast hi
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (w795580.1.trans_lt (by omega)), coeff_zero, zero_mul,
        w948771]
      linarith
  have hT := w691421 (t := t) (y := y) (w582914 w795580) w378371 (by linarith)
  have hY := w691421 (t := t) (y := y) (w102493 w795580) w211699 (by linarith)
  have w094430 : P.natDegree ≠ 0 := hP.natDegree_pos.ne'
  have w994962 : derivative P ≠ 0 := fun h => w094430 (derivative_eq_zero.mp h)
  have w713276 := w719330 hP w994962 (natDegree_derivative_lt w094430)
  have w215061 : D y = -((w578122 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y *
      ((derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)⁻¹) := by
    have h0 := w102466 D y hD P
    rw [hP.root, D.map_zero] at h0
    field_simp
    linear_combination -h0
  have hs1 : 1 ≤ w627449 g := Nat.one_le_iff_ne_zero.mpr (by unfold w627449; positivity)
  have hgs : g ≤ w627449 g := by
    unfold w627449
    calc g ≤ 4 * (g + 1) := by omega
      _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w291223 := hinv F K P t y g (H + g) _ hP w795580 (by linarith) hY
  have w497691 : (1 : ℝ) ≤ w627449 g := by exact_mod_cast hs1
  have hT' := w645148 hT hgs (show H + g ≤ w627449 g * (1 + (H + g)) by nlinarith)
  have w728137 := (w537814 F K t y _ _ _ _ hT' w291223).2
  rw [w215061]
  have hr1 : 1 ≤ w627449 (w627449 g) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold w627449; positivity)
  refine w645148 (w822614 w728137) ?_ ?_
  · unfold w023100
    calc w627449 (w627449 g) = w627449 (w627449 g) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hs1) (by omega)
  · unfold w023100
    push_cast
    have w701365 : (1 : ℝ) ≤ w627449 (w627449 g) := by exact_mod_cast hr1
    set r : ℝ := ((w627449 (w627449 g) : ℕ) : ℝ)
    set s : ℝ := ((w627449 g : ℕ) : ℝ)
    have w944985 : 0 ≤ s * H := mul_nonneg (by linarith) w152520
    have w482210 : 0 ≤ s * g * H := mul_nonneg (mul_nonneg (by linarith) hg0) w152520
    have key : 1 + s * (1 + (H + g)) ≤ s * (g + 2) * (1 + H) := by nlinarith
    calc r * (1 + s * (1 + (H + g))) ≤ r * (s * (g + 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_left key (by linarith)
      _ = r * s * (g + 2) * (1 + H) := by ring

end w387988.w897473
