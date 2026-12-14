module
public import P.M38986

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Filter Topology

private theorem w466828 {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (w573381 : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) (P : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v P)
      Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    exact analyticOnNhd_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (w573381 c)

private theorem w891736 {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (w573381 : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) :
    (RingHom.ker (MvPolynomial.eval₂Hom
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v)).IsPrime := by
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v
  refine (Ideal.isPrime_iff).2 ⟨RingHom.ker_ne_top φ, ?_⟩
  intro P Q hPQ
  rw [RingHom.mem_ker, map_mul] at hPQ
  by_contra w713276
  rw [not_or, RingHom.mem_ker, RingHom.mem_ker] at w713276
  obtain ⟨hP, hQ⟩ := w713276
  obtain ⟨z₁, hz₁⟩ : ∃ z, φ P z ≠ 0 := Function.ne_iff.1 hP
  have w261986 := w466828 v w573381 P
  have w769255 := w466828 v w573381 Q
  have w752278 : ∀ᶠ z in 𝓝 z₁, φ P z ≠ 0 :=
    (w261986 z₁ (Set.mem_univ _)).continuousAt.eventually_ne hz₁
  have w927599 : φ Q =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [w752278] with z hz
    have h0 : φ P z * φ Q z = 0 := congrFun hPQ z
    exact (mul_eq_zero.1 h0).resolve_left hz
  have w264725 := w769255.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁) w927599
  exact hQ (funext fun z => w264725 (Set.mem_univ z))

theorem w114409 : w781692 := by
  intro hθ g M τ σ ε hτ
  refine w891736 _ fun c => ?_
  exact (analyticOnNhd_const.mul (hθ g M τ hτ (σ c)))

end w439130.w611278
