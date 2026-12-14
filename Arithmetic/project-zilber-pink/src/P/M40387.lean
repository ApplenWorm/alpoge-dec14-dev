import P.M36557
import P.M45529

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.w377580
open Matrix v783488 v783488.w851393 v783488.w505966 W

theorem w934566 (hc : Lie.w725101) (ce : Lie.w264051) {D : w063846} (c : w122178 D) : v426578 D = c.N := by
  let R := w567187 D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ
  have inj : Function.Injective R := fun v w e => c.op.2.2.2.1 (by
    rw [← (w368919 (w085891 c v)).2, ← (w368919 (w085891 c w)).2]
    exact congrArg _ e)
  have w510753 : LinearMap.range R = Lie.pp D.L D.y₀ := le_antisymm (by rintro _ ⟨v, rfl⟩; exact (w368919 (w085891 c v)).1) fun b hb => by
    obtain ⟨w, hw⟩ := w505966.v814383 c hc ce (Lie.w596062 D.L D.y₀ b)
    exact ⟨w, by show w567187 _ (c.B *ᵥ w) = b; rw [hw, w669798 (w878429 hb), Lie.w596062, w419120]⟩
  have := LinearMap.finrank_range_of_inj inj
  rw [w510753, (hc _ D.L D.y₀ D.mem).2.2.2.2.1, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact Nat.eq_of_mul_eq_mul_left two_pos this

theorem w159904 (hc : Lie.w725101) (ce : Lie.w264051) (w130284 : w832119) : w363655 := by
  intro D
  obtain ⟨c, -⟩ := w130284 D
  have hN := w934566 hc ce c
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  refine ⟨⟨fun i => c.B *ᵥ Pi.basisFun ℂ _ (i.cast hN), ((Pi.basisFun ℂ _).linearIndependent.comp _ (Fin.cast_injective hN)).map'
    c.B.mulVecLin (LinearMap.ker_eq_bot.2 c.op.2.2.2.1), fun i => w669798 (w085891 c _)⟩, inj, fun β hβ => ?_⟩
  choose w hw using fun i => w505966.v814383 c hc ce (β i)
  have w039685 : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ i, v i • β i := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, hβ.2]
  let T := (LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' e =>
    hβ.1.fintypeLinearCombination_injective (((w039685 v).symm.trans (congrArg _ e)).trans (w039685 v'))) (by simp [hN])).toContinuousLinearEquiv
  have w833838 : ∀ v, c.B *ᵥ T v = ∑ i, v i • β i := w039685
  have e1 : ∀ v, T v ∈ c.Ω → D.co D.y₀ (c.pt (T v)) = ∑ i, v i • β i := fun v w573381 => by
    rw [← (c.bij.2 _ (c.bij.1 _ w573381).1).2.2, (c.bij.1 _ w573381).2, w833838]
  have hO : w131897 D β = T ⁻¹' c.Ω := Set.ext fun v => ⟨fun ⟨y, hy, e⟩ => by
    rw [Set.mem_preimage, ← c.op.2.2.2.1 ((c.bij.2 y hy).2.2.trans (e.trans (w833838 v).symm))]
    exact (c.bij.2 y hy).1, fun w573381 => ⟨_, (c.bij.1 _ w573381).1, e1 v w573381⟩⟩
  rw [hO]
  refine ⟨c.op.1.preimage T.continuous, c.op.2.1.linear_preimage (T.toLinearMap.restrictScalars ℝ),
    T.antilipschitz.isBounded_preimage c.op.2.2.1, (c.w464246.1.continuousOn.comp T.continuous.continuousOn fun _ h => h).congr
      fun v w573381 => ?_, fun y => T.symm (c.cd y), T.symm.continuous.comp_continuousOn c.w464246.2, fun y hy => ?_⟩
  · rw [v749107, ← e1 v w573381]
    exact inj.leftInvOn_invFunOn (c.bij.1 _ w573381).1
  · rw [← w833838, T.apply_symm_apply, (c.bij.2 y hy).2.2]

end w581521.w632733.w377580
