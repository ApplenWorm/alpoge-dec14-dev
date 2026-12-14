import Mathlib
set_option autoImplicit false

namespace w341306.w824680
variable {k : Type} [Field k] [Algebra k ℂ]

theorem v807956 {B E : Type} [CommRing B] [Algebra k B] [Field E] [Algebra k E] (v : B →ₐ[k] E) {c : B} (c0 : v c ≠ 0) : ∃ R : Subalgebra k E,
    (∀ u, u ∈ R ↔ ∃ (n : ℕ) (S : B), v S = v c ^ n * u) ∧ ∀ e : B →ₐ[k] ℂ, (∀ S, v S = 0 → e S = 0) → e c ≠ 0 →
      ∃ ev : R →ₐ[k] ℂ, ∀ (u : R) (n : ℕ) (S : B), v S = v c ^ n * u → ev u = e S / e c ^ n := by
  have w384715 : ∀ {F : Type} [Field F] [Algebra k F] (e : B →ₐ[k] F), e c ≠ 0 → ∃ Λ : Localization.Away c →ₐ[k] F, ∀ S, Λ (algebraMap _ _ S) = e S := fun e h =>
    ⟨IsLocalization.liftAlgHom (M := .powers c) (f := e) fun ⟨_, n, hn⟩ => hn ▸ map_pow e c n ▸ (pow_ne_zero n h).isUnit, fun S => IsLocalization.lift_eq _ S⟩
  obtain ⟨Λ, hΛ⟩ := w384715 v c0
  have sj : ∀ z : Localization.Away c, ∃ (n : ℕ) (S : B), ∀ {F : Type} [Field F] [Algebra k F] (e : B →ₐ[k] F) (Λ : Localization.Away c →ₐ[k] F),
      (∀ S, Λ (algebraMap _ _ S) = e S) → e S = e c ^ n * Λ z := fun z => by
    obtain ⟨n, S, h⟩ := IsLocalization.Away.surj c z
    exact ⟨n, S, fun e Λ a => by rw [← a, ← h, map_mul, map_pow, a, mul_comm]⟩
  refine ⟨Λ.range, fun u => ⟨fun ⟨z, hz⟩ => (sj z).imp fun n a => a.imp fun S b => hz ▸ b v Λ hΛ, fun ⟨n, S, h⟩ => ?_⟩, fun e ke e0 => ?_⟩
  · obtain ⟨i, hi⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c).exists_left_inv
    refine ⟨i ^ n * algebraMap _ _ S, ?_⟩
    show Λ _ = _
    rw [map_mul, map_pow, hΛ, h, ← mul_assoc, ← mul_pow, ← hΛ, ← map_mul, hi, map_one, one_pow, one_mul]
  obtain ⟨Γ, hΓ⟩ := w384715 e e0
  have key : ∀ z (n : ℕ) S, v S = v c ^ n * Λ z → Γ z = e S / e c ^ n := fun z n S h => by
    obtain ⟨m, T, a⟩ := sj z
    have := ke (c ^ m * S - c ^ n * T) (by simp only [map_sub, map_mul, map_pow, h, a v Λ hΛ]; ring)
    simp only [map_sub, map_mul, map_pow, a e Γ hΓ] at this
    rw [eq_div_iff (pow_ne_zero n e0)]
    exact mul_left_cancel₀ (pow_ne_zero m e0) (by linear_combination -this)
  refine ⟨Λ.rangeRestrict.liftOfSurjective Λ.rangeRestrict_surjective Γ fun z hz => ?_, ?_⟩
  · simpa using key z 0 0 (by simpa using (congrArg Subtype.val hz).symm)
  · intro u n S h
    obtain ⟨z, rfl⟩ := Λ.rangeRestrict_surjective u
    exact (AlgHom.liftOfSurjective_apply _ _ _ _ z).trans (key z n S h)

theorem w107538 {A Y ι : Type} [CommRing A] [Algebra k A] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype ι] (Φ : Y → A →ₐ[k] ℂ) (δ : ι → Derivation k A A) (c : ι → ℂ) {y : Y} (w : Y)
    (d : ∀ a, DifferentiableAt ℂ (Φ · a) y) {s : Set A} (hs : Algebra.adjoin k s = ⊤) (h : ∀ a ∈ s, fderiv ℂ (Φ · a) y w = ∑ i, c i * Φ y (δ i a)) (a : A) :
    fderiv ℂ (Φ · a) y w = ∑ i, c i * Φ y (δ i a) := by
  have m : a ∈ Algebra.adjoin k s := hs ▸ trivial
  induction m using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r => simp
  | add a b _ _ ha hb => simp only [map_add, fderiv_fun_add (d a) (d b), add_apply, ha, hb, mul_add, Finset.sum_add_distrib]
  | mul a b _ _ ha hb =>
    simp only [map_mul, fderiv_fun_mul (d a) (d b), add_apply, smul_apply, ha, hb, Derivation.leibniz, smul_eq_mul, map_add, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

omit [Algebra k ℂ] in
theorem v015092 {E ι : Type} [Field E] [Algebra k E] [Fintype ι] {R : Subalgebra k E} (a b : ι → R) : ((∑ i, a i * b i : R) : E) = ∑ i, (b i : E) * a i := by simp [mul_comm]

theorem w375192 {E ι : Type} [Field E] [Algebra k E] [Fintype ι] [DecidableEq ι] {R : Subalgebra k E} (ev : R →ₐ[k] ℂ) (V W : ι → ι → R)
    (h : ∀ i l, ∑ j, (V j l : E) * W i j = if i = l then 1 else 0) : (Matrix.of fun j i => ev (V j i)).det ≠ 0 := by
  refine Matrix.det_ne_zero_of_left_inverse (B := .of fun i j => ev (W i j)) (Matrix.ext fun i l => ?_)
  have : ∑ j, W i j * V j l = if i = l then 1 else 0 := Subtype.ext (by rw [v015092, h]; split_ifs <;> rfl)
  simp only [Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← map_sum, this, Matrix.one_apply, apply_ite ev, map_one, map_zero]

theorem v046139 {Y ι : Type} [TopologicalSpace Y] {U : Set Y} {f : Y → ι → ι → ℂ} (h : ∀ j i, ContinuousOn (f · j i) U) : ContinuousOn (fun y => Matrix.of (f y)) U :=
  continuousOn_pi.2 fun j => continuousOn_pi.2 (h j)

variable {p : ℕ}
theorem w382967 (S : Polynomial (MvPolynomial (Fin p) k)) (y : Fin p → ℂ) (t : ℂ) :
    Polynomial.aevalTower (MvPolynomial.aeval y : MvPolynomial (Fin p) k →ₐ[k] ℂ) t S = (S.map (MvPolynomial.map (algebraMap k ℂ))).eval₂ (MvPolynomial.eval y) t := by
  rw [Polynomial.eval₂_map]
  exact congrArg (S.eval₂ · t) (RingHom.ext fun g => (MvPolynomial.eval_map _ y g).symm)

theorem w464246 (S : Polynomial (MvPolynomial (Fin p) k)) {σ : (Fin p → ℂ) → ℂ} {y : Fin p → ℂ} (h : AnalyticAt ℂ σ y) :
    AnalyticAt ℂ (fun y => Polynomial.aevalTower (MvPolynomial.aeval y : MvPolynomial (Fin p) k →ₐ[k] ℂ) (σ y) S) y := by
  simp only [w382967, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticOnNhd.eval_mvPolynomial _ y trivial).mul (h.pow i)
end w341306.w824680
