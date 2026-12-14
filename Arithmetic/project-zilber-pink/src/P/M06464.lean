import P.M68241
import P.M45529

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix Complex Filter Topology w174642.B w581521.v783488 w581521.v783488.w851393 w581521.v783488.w690583 w581521.v783488.w309628 w581521.v783488.w505966
open w581521.w964983 (w379299)
open w581521.N (v298013 w165337)
open w581521.N.w019269 (w508730 w863079 w356276 w402188)
variable {D : w063846} (c : w122178 D) {t : w427199 D.n ℝ} (g : w379299 D t) {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include g h

theorem w068416 : AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v := by
  have w109143 := L.w337615
  obtain ⟨F, -, hF⟩ := left c
  have w156992 : ∀ u, v298013 D (D.e2 (c.B *ᵥ u)) := fun u => (w109143 D).1 _ (((w109143 D).2.2 _ w347119).2.1 _ (w669798 (w085891 c u)))
  have ga : ∀ u, v298013 D (t.map ofReal * D.e2 (c.B *ᵥ u)) := fun u => N.w019269.w165106 (w731153 g.1) (w156992 u)
  have tg : ∀ u ∈ c.Ω, w165337 D (t.map ofReal * D.e2 (c.B *ᵥ u)) D.y₀ (t *ᵥ c.pt u) := fun u hu => by
    have tr := (((L.w172982 D).1 _ w347119).2 _ (c.bij.1 u hu).1).2.1
    rw [w929001 c hu] at tr
    exact (w964983.Y.w354353 w109143 w347119 (w156992 u) tr (w731153 g.1)).1 (w104969 g (c.bij.1 u hu).1)
  have w464246 : w508730 (w356276 v) fun u => t.map ofReal * D.e2 (c.B *ᵥ u) := (w508730.const _).mul (w863079.e2 (w402188.2 (v957874 c.B.mulVecLin v)))
  refine ((v957874 F _).comp (w964983.Y.w754151 w109143 w557745 w347119 w464246 ga (tg v h)).2.2).congr ((c.op.1.eventually_mem h).mono fun u hu => ?_)
  show F (D.co D.y₀ (w964983.Y.w007744 D.y₀ (t.map ofReal * D.e2 (c.B *ᵥ u)))) = c.cd (t *ᵥ c.pt u)
  rw [w964983.Y.w911380 w109143 w347119 (ga u) (tg u hu)]
  exact hF _ (g.2 _ (c.bij.1 u hu).1)

theorem w117297 : D.w825404 (t.map ofReal) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap).det = 1 := by
  have hc := L.w764984
  have ce := L.w926741
  obtain ⟨m1, w066881, -⟩ := c.bij.2 _ (g.2 _ (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (t *ᵥ c.pt v)) v
    (c.w464246.1 _ m1).differentiableAt.hasFDerivAt
    ((w068416 c g h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap t.mulVecLin).hasFDerivAt.comp v
        (c.w464246.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (g.2 _ (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (t *ᵥ c.pt v)) (A *ᵥ w) = t *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have w694113 : ∀ η w, D.w046811 D.y₀ *ᵥ η = I • η →
      v027078 D (t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = v027078 D η (c.B *ᵥ w) := fun η w e => by
    have f := v761929 c hc ce h e
    have p := v908891 c hc ce m1 (u := t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [w066881, w063846.w046811, L.w801708, mulVec_mulVec, ← (w731153 g.1).2, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w579066 (E := (D.w046811 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) w096610
      (w778835 D.mem) (shift (w085891 c v)) (w085891 c w)
    have z' : ∀ x, v027078 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← w494863, z, map_zero]
    rw [e2, L.w801708, w156724, N.w019269.w617032 (w731153 g.1), ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((v908891 c hc ce h f w).symm.trans p)]
    simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := v814383 c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.v132842 D.y₀ * t.map ofReal * D.e2 (c.B *ᵥ v) * D.v132842 D.y₀ + (1 - D.v132842 D.y₀))ᵀ * w825663 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = w825663 D.L ℂ := w307637 fun u x => by
    have b : ∀ s w, v027078 D (D.v132842 D.y₀ *ᵥ s) (c.B *ᵥ w) = v027078 D s (c.B *ᵥ w) := fun s w => by
      rw [← w201046, w669798 (w085891 c w)]
    have a := w694113 _ (G *ᵥ x) (w366738 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← w156724, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = v027078 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, w201046, w617225 (w366738 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [w063846.w825404, w929001 c h]
  exact mul_right_cancel₀ (w084195 D.mem) (this.trans (one_mul _).symm)

omit g h in
theorem w628987 : w538051 := fun _ c _ g _ h => ⟨w068416 c g h, by
  rw [mul_comm, ← w117297 c g h, LinearMap.det_toMatrix']⟩

end w581521.Z.w384949
