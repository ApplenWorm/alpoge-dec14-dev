import P.M92253
import P.M47911
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w256058
open Matrix Complex Filter Topology w581521.L
variable {D D₁ : w063846} {c z : w295602 D.n ℝ} {w : ℂ → w295602 D.n ℝ}

theorem w441321 {F} (h : D.w750543 F) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.X) (d : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0) :
    DifferentiableAt ℂ (fun t => F (w t)) 0 :=
  let ⟨_, p, q⟩ := h
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  (((p _ ⟨_, m 0 o, rfl⟩).comp 0 (d.differentiableWithinAt (s := Metric.ball 0 1)) fun t u => Set.mem_image_of_mem _ (m t u)).congr
    (fun t u => q _ (m t u))
    (q _ (m 0 o))).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
theorem w329186 (a : D.w676963 w) : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0 :=
  (differentiableOn_pi.2 a.1).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
variable (ch : N.w722121)
include ch
theorem w683317 (w109143 : N.w781405) (w557745 : N.w943397) (a : D.w676963 w) : DifferentiableAt ℂ (fun t => D.co (w 0) (w t)) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h := a.2.1 0 (Metric.mem_ball_self one_pos)
  have k := ((ch D).1 _ m0).2
  have u : ∀ x ∈ D.X, N.v298013 D (D.e2 (D.co D.y₀ x)) := fun x b => (w109143 D).1 _ (((w109143 D).2.2 _ m0).2.1 _ (k x b).1)
  obtain ⟨Φ, w464246, -, ev⟩ := w557745 D _ h _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := w954675.v308409 (u _ h).2 i
  generalize (D.e2 (D.co D.y₀ (w 0)))⁻¹ = B at i i'
  have d : DifferentiableAt ℂ (fun t i j => (D.e2 (D.co D.y₀ (w t)) * B) i j) 0 := differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => by
    have := differentiableAt_pi.1 (w329186 a)
    simp only [w063846.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine (DifferentiableAt.comp 0 (Eq.mpr (congrArg (DifferentiableAt ℂ Φ) i) w464246.differentiableAt) d).congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.tendsto.eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i) (ev _ self_mem_nhdsWithin)),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with t e b
  have g : N.v298013 D (D.e2 (D.co D.y₀ (w t)) * B) := ⟨det_mul _ B ▸ (u _ (a.2.1 t b)).1.mul (isUnit_det_of_left_inverse i), w954675.mul (u _ (a.2.1 t b)).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e g
  rw [(((w109143 D).2.2 _ h).2.2.2 _ y g e1).1 (w t) (((((w109143 D).2.2 _ m0).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ (a.2.1 t b)).2.1))]
  exact e2
theorem w384648 {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} (l : Top.w925012 D₁ D α z) {x y : w295602 D₁.n ℝ} (hx : x ∈ D₁.X) (hy : y ∈ D₁.X) :
    D.co (w343542 α *ᵥ x + z) (w343542 α *ᵥ y + z) = (w343542 α).map ofReal *ᵥ D₁.co x y := by
  have r : ∀ y, ad D.L ℝ (w343542 α *ᵥ y) * w343542 α = w343542 α * ad D₁.L ℝ y := fun y => by
    have : ∀ i, ad D.L ℝ (w343542 α *ᵥ Pi.single i 1) * w343542 α = w343542 α * ad D₁.L ℝ (Pi.single i 1) := fun i => by
      rw [show Pi.single i (1 : ℝ) = w729349 (Pi.single i 1) from funext fun j => by simp [w729349, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)],
        w506176, w691207, w691207, ← w932100, ← w932100, l.lie]
    rw [pi_eq_sum_univ' y]
    simp only [mulVec_sum, mulVec_smul, w963047, w758509, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, this]
  have a : ∀ y, D.w046811 (w343542 α *ᵥ y + z) * (w343542 α).map ofReal = (w343542 α).map ofReal * D₁.w046811 y := fun y => by
    rw [w063846.w046811, w063846.w046811, w108612, w108612]
    refine (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) ?_).trans (Matrix.map_mul (f := ofRealHom)))
    rw [w512220, Matrix.add_mul, r, l.w481399.1, add_zero]
  have b : D.w046811 (w343542 α *ᵥ y + z) *ᵥ v337716 z = 0 := by
    rw [w063846.w046811, w108612, ← w801708, w512220, add_mulVec, w567354, w605519, mulVec_mulVec, l.w481399.1]
    exact funext fun i => by simp [v337716]
  have s : v337716 (w343542 α *ᵥ x + z) = (w343542 α).map ofReal *ᵥ v337716 x + v337716 z := w801708 (w343542 α) x ▸ funext fun i => ofReal_add _ _
  have d := (((ch D).1 _ (l.mem x hx)).2 _ (l.mem y hy)).2.2.1.isUnit
  have d₁ := (((ch D₁).1 _ hx).2 _ hy).2.2.1.isUnit
  generalize (w343542 α).map ofReal = G at a s
  have p : ∀ y, D.pm (w343542 α *ᵥ y + z) * G = G * D₁.pm y := fun y => by
    simp only [w063846.pm, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, a]
    rw [← Matrix.mul_assoc, a, Matrix.mul_assoc]
  have q : ∀ y, (1 - D.pm (w343542 α *ᵥ y + z)) * G = G * (1 - D₁.pm y) := fun y => by
    rw [Matrix.mul_sub, Matrix.sub_mul, p, Matrix.mul_one, Matrix.one_mul]
  rw [w063846.co, w063846.co, s, mulVec_add, show D.pm (w343542 α *ᵥ y + z) *ᵥ v337716 z = 0 by simp [w063846.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, b], add_zero,
    mulVec_smul]
  simp only [mulVec_mulVec, p]
  have e : (D.pm (w343542 α *ᵥ y + z) * D.pm (w343542 α *ᵥ x + z) + (1 - D.pm (w343542 α *ᵥ y + z)) * (1 - D.pm (w343542 α *ᵥ x + z))) * G =
      G * (D₁.pm y * D₁.pm x + (1 - D₁.pm y) * (1 - D₁.pm x)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, p, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, q, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [← nonsing_inv_mul_cancel_left _ (G * (_ * _)) d, ← Matrix.mul_assoc _ G (_ * _), e, Matrix.mul_assoc G, mul_nonsing_inv_cancel_left _ _ d₁]
variable {𝔱 U : w508236 D.n} {w141602 : w508236 D₁.n} {φ : Matrix (Fin D.n) (Fin D₁.n) ℤ}
omit ch in
theorem w608088 : w343542 (φ.map Int.cast) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w001378 (w109143 : N.w781405) (w557745 : N.w943397) (l : w426908 c 𝔱 U D₁ w141602 φ z) (a : D.w676963 w) (w579066 : w 0 = c) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.v460018 U c) :
    ∃ w₁ : ℂ → w295602 D₁.n ℝ, w₁ 0 = D₁.y₀ ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w₁ t ∈ D₁.X ∧ φ.map Int.cast *ᵥ w₁ t + z = w t) ∧
      ∀ F, D₁.w750543 F → DifferentiableAt ℂ (fun t => F (w₁ t)) 0 := by
  rw [l.pt.2] at m
  choose! w₁ m1 w066881 using m
  obtain ⟨ψ, e⟩ : ∃ ψ : Matrix (Fin D₁.n) (Fin D.n) ℝ, ψ * φ.map (Int.cast : ℤ → ℝ) = 1 := by
    have : (φᵀ * φ).det ≠ 0 := fun t => by
      obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 t
      exact a (l.w384715.2.1 ((dotProduct_self_eq_zero.1 (by rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, b, zero_dotProduct])).trans
        (mulVec_zero φ).symm))
    refine ⟨((φᵀ * φ).map (Int.castRingHom ℝ))⁻¹ * φᵀ.map (Int.castRingHom ℝ), ?_⟩
    rw [Matrix.mul_assoc]
    exact (congrArg _ Matrix.map_mul.symm).trans (nonsing_inv_mul _ ((Int.castRingHom ℝ).map_det (φᵀ * φ) ▸ (Int.cast_ne_zero.2 this).isUnit))
  refine ⟨w₁, ?_, fun t b => ⟨m1 t b, w066881 t b⟩, fun F h => w441321 h m1 ?_⟩
  · simpa only [mulVec_mulVec, e, one_mulVec] using congrArg (ψ *ᵥ ·) (add_right_cancel ((w066881 0 (Metric.mem_ball_self one_pos)).trans (w579066.trans l.pt.1)))
  refine (((ψ.map ofReal).mulVecLin.toContinuousLinearMap.differentiableAt).comp 0 (w683317 ch w109143 w557745 a)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t b
  show _ = ψ.map ofReal *ᵥ D.co (w 0) (w t)
  rw [w579066, l.pt.1, ← w066881 t b, ← w608088, w384648 ch l.w384715.1 (mem_connectedComponentIn D₁.mem) (m1 t b), mulVec_mulVec, w608088]
  exact ((congrArg (· *ᵥ _) ((Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) e).trans
    (Matrix.map_one _ ofReal_zero ofReal_one)))).trans (one_mulVec _)).symm
omit ch in
theorem w957844 (l : w426908 c 𝔱 U D₁ w141602 φ z) {α : w427199 D.n ℚ} (h : ∀ a ∈ D.w481399 U, α *ᵥ a = a) : w343542 α *ᵥ z = z := by
  refine (w934931 (W := (w343542 α).mulVecLin.eqLocus .id)).2 (fun a b => (w506176 α a).trans (congrArg w729349 (h a b))) (w990276.2 fun ψ => w860166.2 fun x b => ?_)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose x' e using hd
  replace e : w684624 x' = (d.1 : ℚ) • x := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  obtain ⟨x₁, rfl⟩ := (l.w384715.2.2 x').1 (e ▸ U.smul_mem _ b)
  refine (smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2) : (d.1 : ℚ) ≠ 0)).1 ?_
  rw [← smul_mulVec, ← w758509, ← e, w605519, ← w194913, show w684624 (φ *ᵥ x₁) = φ.map Int.cast *ᵥ w684624 x₁ from funext ((Int.castRingHom ℚ).map_mulVec φ x₁),
    ← w506176, mulVec_mulVec, l.w384715.1.w481399.1, zero_mulVec]
  exact funext fun i => by simp

end w581521.w243304.w256058
