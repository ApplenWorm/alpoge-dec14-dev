import P.M68241

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix Complex Filter Topology Metric w581521.L
open w581521.N (v298013 w165337)
open w581521.w964983 (w379299 v376252)
open w581521.w964983.Y w581521.N.w019269
open w581521.w964983.P (w350410)
variable {D : w063846}

theorem w098123 (a b c : ℂ) : HasDerivAt (fun ζ : ℂ => a + ζ * b + ζ * ζ * c) b 0 :=
  ((((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' (0 : ℂ))).mul_const c)).congr_deriv (by simp)
theorem w492442 (Z : w295602 D.n ℂ) : HasDerivAt (fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j) (fun i j => ad D.L ℂ Z i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have : (fun ζ : ℂ => D.e2 (ζ • Z) i j) =
        fun ζ => (1 : w427199 D.n ℂ) i j + ζ * ad D.L ℂ Z i j + ζ * ζ * (2⁻¹ * (ad D.L ℂ Z ^ 2) i j) := funext fun ζ => by
      rw [w063846.e2, L.w758509, smul_pow]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    show HasDerivAt (fun ζ : ℂ => D.e2 (ζ • Z) i j) (ad D.L ℂ Z i j) 0
    rw [this]
    exact w098123 _ _ _
theorem w004499 {C t : ℝ} (w246440 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C) {Z : w295602 D.n ℂ} (h3 : ad D.L ℂ Z ^ 3 = 0) (t0 : 0 < t)
    (h : ∀ ζ ∈ ball (0 : ℂ) t, ∃ p, w165337 D (D.e2 (ζ • Z)) D.y₀ p) : ‖D.pm D.y₀ *ᵥ Z‖ ≤ C / t := by
  have w109143 := w337615
  have ga : ∀ ζ : ℂ, v298013 D (D.e2 (ζ • Z)) := fun ζ => (w109143 D).1 _ (by rw [L.w758509, smul_pow, h3, smul_zero])
  have w464246 : ∀ p : ℂ, w508730 (w356276 p) fun ζ : ℂ => D.e2 (ζ • Z) := fun p => w863079.e2 (w402188.2 (analyticAt_id.smul analyticAt_const))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → w295602 D.n ℂ, φ = fun ζ => D.co D.y₀ (w007744 D.y₀ (D.e2 (ζ • Z))) := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ φ (ball 0 t) := fun ζ hζ => by
    rw [hφ]; exact (w754151 w109143 w557745 w350410 (w464246 ζ) ga (v554185 (h ζ hζ))).2.2.differentiableAt.differentiableWithinAt
  have w400965 : D.e2 ((0 : ℂ) • Z) = 1 := by rw [zero_smul, w043041]
  have w425015 : φ 0 = 0 := by rw [congrFun hφ 0, w400965, w911380 w109143 w350410 w069774 (w005828 w350410), w598952]
  have b := norm_deriv_le_div_of_mapsTo_ball d (R₂ := C) (fun ζ hζ => by
    rw [w425015, mem_closedBall_zero_iff, congrFun hφ ζ]; exact w246440 _ (v554185 (h ζ hζ)).1) t0
  obtain ⟨Φ, w079063, w976041, k⟩ := w557745 D _ w350410 _ w350410
  have w979360 : (fun i j => D.e2 ((0 : ℂ) • Z) i j) = (1 : w427199 D.n ℂ) := w400965
  have w130284 := (w492442 Z).continuousAt.tendsto
  rw [w979360] at w130284
  have ev : φ =ᶠ[𝓝 0] Φ ∘ fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j := (w130284.eventually (k _ univ_mem)).mono fun ζ hζ => by
    obtain ⟨y, -, w583709, w462446⟩ := hζ (ga ζ)
    rw [congrFun hφ ζ, w911380 w109143 w350410 (ga ζ) w583709]
    exact w462446
  rw [ev.deriv_eq, (w079063.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (w492442 Z) w979360.symm).deriv] at b
  exact (congrArg norm (w976041 Z rfl)).symm.trans_le b

end w581521.Z.w384949
