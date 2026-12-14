import P.M64402

namespace w439130.w611278.Dual

theorem w293413 : w407598 := by
  intro _ g M hM τ hE hτ g' M' τ' J _ T hM' w745764 hτ' hT σ z w hzw
  have t := w750708.tor hM hE hτ
  have t' := w750708.tor hM' w745764 hτ'
  have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap w687479 ℂ) = algebraMap w687479 ℂ := RingHom.ext fun a => σ.commutes a
  obtain ⟨p, d, hhom, w713276, hp⟩ := t.w727006 t' (LinearMap.toContinuousLinearMap T)
    (fun z hz => (w750708.w265595 _).2 (hT z fun j => (w750708.w265595 _).1 (hz j))) w
  choose κ hκ using hzw
  have w568087 : ∀ j, κ j ≠ 0 := fun j h0 => t.ne (z j) (funext fun i => by
    have e := congrFun (hκ j) i
    rw [h0, zero_smul] at e
    exact (map_eq_zero_iff σ σ.injective).1 e)
  obtain ⟨s, s₀, hs⟩ := w123946.w558354.w202881 (ι := fun _ : J => w935068 g M) (algebraMap w687479 ℂ) w568087 d
  beta_reduce at w713276 hp
  obtain ⟨w684624, hcz⟩ := hp z
  obtain ⟨w364621, w351557⟩ := hp w
  have key : ∀ k, σ (MvPolynomial.eval₂ (algebraMap w687479 ℂ) (fun s => w304546 M τ (z s.1) s.2) (p k)) =
      s * MvPolynomial.eval₂ (algebraMap w687479 ℂ) (fun s => w304546 M τ (w s.1) s.2) (p k) := fun k => by
    have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap w687479 ℂ)
      (fun s : (Σ _ : J, w935068 g M) => w304546 M τ (z s.1) s.2) (p k)
    rw [hcomp] at e
    refine e.trans ((congrArg (fun x => MvPolynomial.eval₂ (algebraMap w687479 ℂ) x (p k)) (funext fun s => ?_)).trans
      (hs _ _ (hhom k)))
    exact congrFun (hκ s.1) s.2
  have w723777 : σ w684624 ≠ 0 := by
    intro h0
    rw [map_eq_zero_iff σ σ.injective] at h0
    apply w713276
    funext k
    have e := key k
    rw [congrFun hcz k, h0, zero_smul, Pi.zero_apply, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left s₀
  refine ⟨(σ w684624)⁻¹ * (s * w364621), funext fun k => ?_⟩
  have e := key k
  rw [congrFun hcz k, congrFun w351557 k] at e
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, LinearMap.coe_toContinuousLinearMap'] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination e

end w439130.w611278.Dual
