import P.M90764

set_option autoImplicit false
namespace w675311.w438664
open Filter Topology Metric

theorem lift {k A' A : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A]
    (e : A') [IsLocalization.Away e A] {D' : Derivation k A' A'} {D : Derivation k A A} (hD : ∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x))
    (φ : A →ₐ[k] ℂ) (Φ : ℂ → A' →ₐ[k] ℂ) {U : Set ℂ} (o : IsOpen U) (h : ∀ s ∈ U, (∀ a, HasDerivAt (fun t => Φ t a) (Φ s (D' a)) s) ∧ Φ s e ≠ 0)
    (h0 : ∀ a, Φ 0 a = φ (algebraMap A' A a)) : ∃ Ψ : ℂ → A →ₐ[k] ℂ, Ψ 0 = φ ∧ ∀ s ∈ U, ∀ x, HasDerivAt (fun t => Ψ t x) (Ψ s (D x)) s := by
  have : ∀ s, ∃ Ψ : A →ₐ[k] ℂ, (s = 0 → Ψ = φ) ∧ (s ∈ U → ∀ a, Ψ (algebraMap A' A a) = Φ s a) := fun s => by
    by_cases z : s = 0
    · exact ⟨φ, fun _ => rfl, fun _ a => by rw [z, h0]⟩
    by_cases m : s ∈ U
    · have l := IsLocalization.Away.lift_eq (S := A) e (g := (Φ s : A' →+* ℂ)) (h s m).2.isUnit
      exact ⟨⟨_, fun c => (congrArg _ (IsScalarTower.algebraMap_apply k A' A c)).trans ((l _).trans ((Φ s).commutes c))⟩, fun a => (z a).elim, fun _ => l⟩
    · exact ⟨φ, fun _ => rfl, fun a => (m a).elim⟩
  choose Ψ h1 h2 using this
  refine ⟨Ψ, h1 0 rfl, fun s hs x => ?_⟩
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj e x
  rw [← map_pow] at ha
  have n0 : ∀ t ∈ U, Φ t (e ^ n) ≠ 0 := fun t ht => by rw [map_pow]; exact pow_ne_zero _ (h t ht).2
  have q : ∀ t ∈ U, Ψ t x * Φ t (e ^ n) = Φ t a := fun t ht => by rw [← h2 t ht, ← h2 t ht, ← ha, map_mul]
  have d := congrArg (fun z => Ψ s (D z)) ha
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hD, h2 s hs] at d
  refine ((((h s hs).1 a).fun_div ((h s hs).1 (e ^ n)) (n0 s hs)).congr_of_eventuallyEq
    ((o.eventually_mem hs).mono fun t ht => eq_div_of_mul_eq (n0 t ht) (q t ht))).congr_deriv ?_
  rw [← d, ← q s hs, div_eq_iff (pow_ne_zero 2 (n0 s hs))]
  ring

theorem bound (fl : w341306.v078632) (w590779 : w984768) (w169351 : v619242) : w352120 := by
  intro s N n d a b c θ k A' A ι _ _ _ _ _ _ _ _ _ y e u _ D' D F m hy he hD hF
  obtain ⟨r, B, w858269, h⟩ := fl k A' ι y D' hy
  refine ⟨r, √(2 / c) * B, fun φ R w588463 hR => ?_⟩
  obtain ⟨Φ, h0, h1⟩ := h (φ.comp (IsScalarTower.toAlgHom k A' A)) R w588463 hR
  obtain ⟨Ψ, rfl, h2⟩ := lift e hD φ Φ isOpen_ball (fun s hs => ⟨(h1 s hs).1, (h1 s hs).2 e u he
    ((IsLocalization.Away.algebraMap_isUnit e).map φ).ne_zero⟩) fun a => by rw [h0]; rfl
  have p : 0 < B * R ^ r := by positivity
  obtain ⟨w002935, w341183⟩ := w590779 s N n d a b 1 k A F (ball 0 (B * R ^ r)⁻¹) (fun z => Ψ (z 0)) hF isOpen_ball fun x z hz =>
    AnalyticAt.comp (g := fun t => Ψ t x) (f := fun z : Fin 1 → ℂ => z 0) (DifferentiableOn.analyticOnNhd (fun t ht => (h2 t ht x).differentiableAt.differentiableWithinAt)
      isOpen_ball _ (mem_ball_zero_iff.2 ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.1 hz)))) ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z)
  have := w169351 N n d a b _ c _ θ _ m (inv_pos.2 p) w002935
  rw [w456816, w341183 1 (fun _ => D) (fun _ => 1) 0 _ fun x => by
    have := ((h2 0 (mem_ball_self (inv_pos.2 p)) x).comp_hasFDerivAt (0 : Fin 1 → ℂ) (hasFDerivAt_apply (𝕜 := ℂ) 0 0)).fderiv
    rw [Function.comp_def] at this
    simp [this], Fin.sum_univ_one, one_smul, inv_pow, div_inv_eq_mul] at this
  have c0 := m.pos
  rw [mul_assoc]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' c0]
  exact this

end w675311.w438664
