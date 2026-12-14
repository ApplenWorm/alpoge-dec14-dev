import P.M30243
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}

theorem w635917 (w367541 : w468798.w153466) (γ : w467740 g) (v : w541248 g) (w573381 : v ∈ w624951 g) : sym (w177209 γ v) = v089970 γ.1 (sym v) := by
  obtain ⟨hd, -, e, -⟩ := (w367541 g).2.2.2 γ v w573381
  rw [← Matrix.fromBlocks_toBlocks (w154094 ℂ γ), Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at e
  have e1 := (Matrix.fromRows_inj e).1
  rw [Matrix.mul_one] at e1
  have e2 : v089970 γ.1 (sym v) = ((w154094 ℂ γ).toBlocks₁₁ * sym v + (w154094 ℂ γ).toBlocks₁₂) * (den γ.1 (sym v))⁻¹ := rfl
  rw [e2, e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.mul_one]

theorem w537100 (A : v460876 g ℝ) : ∃ B, w488775 B A :=
  ⟨∑ p : w613553 g × w613553 g, ‖A p.1 p.2‖, fun i j =>
    Finset.single_le_sum (f := fun p : w613553 g × w613553 g => ‖A p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))⟩

theorem w379476 (τ : w300491 g) (hτ : τ ∈ w499241 g) (x : w613553 g → ℝ) : 0 ≤ v156560 τ x := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hx, w056436 τ hτ.1]
  exact add_nonneg (hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg _) (hτ.2.posSemidef.dotProduct_mulVec_nonneg _)

theorem w463453 {R : Type} [Ring R] (ν : R) (h : ν * ν = 0) (n : ℕ) : (1 + ν) ^ n = 1 + n • ν := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, succ_nsmul]; abel

theorem w905648 : w358812 := by
  intro w367541 w030712 w180622 w773225 w317477 w443008 g m β T han hm hm0 hT hper
  obtain ⟨C, w821773, hC⟩ := w180622 g
  have hyI : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ v017302 := fun y hy => by simpa [v017302] using hy
  have w081924 : ∀ u ∈ v017302, ∀ n : ℕ, u + n * m ∈ v017302 := fun u hu n => by simpa [v017302] using hu
  have iter : ∀ u ∈ v017302, ∀ n : ℕ, β (u + n * m) = w177209 (T ^ n) (β u) := by
    intro u hu n
    induction n with
    | zero => rw [pow_zero, (w367541 g).2.2.1 _ (hm hu)]; simp
    | succ n ih =>
      rw [pow_succ', ((w367541 g).2.2.2 _ _ (hm hu)).2.2.2, ← ih, ← hper _ (w081924 u hu n)]
      congr 1
      push_cast
      ring
  have eqv : ∀ y : ℝ, 0 < y → ∀ n : ℕ,
      Eqv ((n * m / y) ^ 2 + 4) (sym (β (y * I))) (sym (w177209 (T ^ n) (β (y * I)))) := by
    intro y hy n
    have h := w773225 g β han hm _ (hyI y hy) _ (w081924 _ (hyI y hy) n)
    rw [iter _ (hyI y hy)] at h
    have e : ‖(y : ℂ) * I + n * m - (starRingEnd ℂ) (y * I)‖ ^ 2 / (((y : ℂ) * I + n * m).im * ((y : ℂ) * I).im) =
        (n * m / y) ^ 2 + 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      field_simp
      ring
    rwa [e] at h
  have w609506 : ∀ y : ℝ, 0 < y → ∀ (n : ℕ) x,
      v156560 (sym (β (y * I))) (w154094 ℝ (T ^ n) *ᵥ x) ≤ ((n * m / y) ^ 2 + 4) * v156560 (sym (β (y * I))) x := by
    intro y hy n x
    rw [← w241468 w030712 (T ^ n) _ (hm (hyI y hy)) x]
    exact (eqv y hy n _).2
  have hν : (T.1 - 1) * (T.1 - 1) = 0 := by
    have h1 : sym (β ((1 : ℝ) * I)) ∈ w499241 g := hm (hyI 1 one_pos)
    obtain ⟨B, hB⟩ := w537100 (w040329 (sym (β ((1 : ℝ) * I))))
    refine w317477 _ T.1 (C * B * (m + 2)) hT fun n i j => ?_
    have := ((hC _ h1).2.2.2 _ h1).1 B ((m + 2) * (n + 1)) (w154094 ℝ (T ^ n)) (by positivity) hB hB (fun x =>
      (w609506 1 one_pos n x).trans (mul_le_mul_of_nonneg_right (by
        have a1 : (0 : ℝ) ≤ n := by positivity
        have a2 : (0 : ℝ) ≤ m := by positivity
        have a3 : (n * m + 2 : ℝ) ≤ (m + 2) * (n + 1) := by nlinarith
        have w560602 := pow_le_pow_left₀ (by positivity) a3 2
        rw [div_one]
        nlinarith [mul_nonneg a1 a2]) (w379476 _ h1 x))) i j
    rw [mul_assoc (C * B), ← SubmonoidClass.coe_pow, ← Int.norm_cast_real]
    exact this
  have w313712 : T = 1 → ∃ b, w977758 β b ∧ Eqv (4 * m) (sym (β I)) (sym b) := fun h =>
    w443008 g m β han hm hm0 fun u hu => by rw [hper u hu, h, (w367541 g).2.2.1 _ (hm hu)]
  have hrec : w470272 β → T = 1 := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (C * B * 4) 0)
    have w143865 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    obtain ⟨y, ⟨γ, hγ⟩, hy⟩ := (hB.and_eventually (eventually_ge_atTop ((n : ℝ) * m))).exists
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have w573381 := hm (hyI y hy0)
    have hv' : sym (w177209 γ (β (y * I))) ∈ w499241 g := ((w367541 g).2.2.2 γ _ w573381).2.1
    have w543610 : (w154094 ℝ T - 1) * (w154094 ℝ T - 1) = 0 := by
      have := congrArg (Int.castRingHom ℝ).mapMatrix hν
      rw [map_mul, map_sub, map_one, map_zero] at this
      exact this
    have hp : w154094 ℝ (T ^ n) = 1 + n • (w154094 ℝ T - 1) := by
      rw [← w463453 _ w543610, add_sub_cancel]
      exact map_pow (Int.castRingHom ℝ).mapMatrix T.1 n
    have h1 : ∀ x, v156560 (sym (β (y * I))) ((w154094 ℝ T - 1) *ᵥ x) ≤ (4 / n) ^ 2 * v156560 (sym (β (y * I))) x := by
      intro x
      have a1 := w609506 y hy0 n x
      have a2 := w379476 _ w573381 x
      have a3 : ((n * m / y) ^ 2 + 4 : ℝ) ≤ 5 := by
        have := pow_le_one₀ (n := 2) (by positivity) ((div_le_one hy0).2 hy)
        linarith
      have w560602 := w379476 _ w573381 ((2 : ℝ) • x + (n : ℝ) • ((w154094 ℝ T - 1) *ᵥ x))
      rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at a1
      generalize (w154094 ℝ T - 1) *ᵥ x = z at a1 w560602 ⊢
      have w531508 := a1.trans (mul_le_mul_of_nonneg_right a3 a2)
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      simp only [v156560, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at a2 w560602 w531508 ⊢
      nlinarith
    have hi : w154094 ℝ γ * w154094 ℝ γ⁻¹ = 1 := by rw [← w731977, mul_inv_cancel, w081880]
    have e : w154094 ℝ (γ * T * γ⁻¹) - 1 = w154094 ℝ γ * ((w154094 ℝ T - 1) * w154094 ℝ γ⁻¹) := by
      rw [w731977, w731977, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hi, Matrix.mul_assoc]
    have h2 := ((hC _ hv').2.2.2 _ hv').1 B (4 / n) (w154094 ℝ (γ * T * γ⁻¹) - 1) (by positivity) hγ hγ fun x => by
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, w241468 w030712 γ _ w573381]
      refine (h1 _).trans (le_of_eq ?_)
      rw [← w241468 w030712 γ _ w573381, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have h3 : C * B * (4 / n) < 1 := by
      rw [← mul_div_assoc, div_lt_one w143865]
      exact lt_of_le_of_lt (le_max_left _ _) hn
    have h4 : γ * T * γ⁻¹ = 1 := by
      refine Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
      have a1 := lt_of_le_of_lt (h2 i j) h3
      have a2 : (w154094 ℝ (γ * T * γ⁻¹) - 1) i j = ((((γ * T * γ⁻¹).1 - (1 : w467740 g).1) i j : ℤ) : ℝ) := by
        rw [← w081880, Matrix.sub_apply, Matrix.sub_apply, Int.cast_sub]
        rfl
      rw [a2, Real.norm_eq_abs, ← Int.cast_abs] at a1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast a1)
    simpa using h4
  refine ⟨hν, ?_, fun h => (w313712 h).imp fun _ h => h.1, hrec, ?_, fun b hb => ?_⟩
  · have h1 := SymplecticGroup.mem_iff'.1 T.2
    have h2 : T.1 * (1 - (T.1 - 1)) = 1 := by
      have : T.1 * (1 - (T.1 - 1)) = 1 - (T.1 - 1) * (T.1 - 1) := by noncomm_ring
      rw [this, hν, sub_zero]
    have h3 : T.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * (1 - (T.1 - 1)) := by
      conv_rhs => rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
    unfold w238469
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, h3]
    noncomm_ring
  · have := eqv 1 one_pos 1
    rw [pow_one, w635917 w367541 _ _ (hm (hyI 1 one_pos))] at this
    simpa using this
  · obtain ⟨B, hB⟩ := w537100 (w990159 b)
    have h1 : ∀ᶠ y : ℝ in atTop, ∀ i j, ‖w990159 (β (y * I)) i j‖ ≤ B + 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have := (((w030712 g).2.1 i j b hb.1).continuousAt.tendsto.comp hb.2).norm
      exact this.eventually_le_const (lt_of_le_of_lt (hB i j) (lt_add_one B))
    obtain ⟨b', hb', hE⟩ := w313712 (hrec ⟨B + 1, ((h1.and (eventually_gt_atTop 0)).mono fun y hy =>
      ⟨1, by rw [(w367541 g).2.2.1 _ (hm (hyI y hy.2))]; exact hy.1⟩).frequently⟩)
    rwa [tendsto_nhds_unique hb.2 hb'.2]

end w810138.w527224
