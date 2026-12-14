import P.M38261
import P.M44050
import P.M92043
import P.M12865
import P.M51659

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial w277889 Filter Topology

variable {g M r : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w100347.v403105 (h : w100347 f Λ) (dep : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ),
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧ ∀ z, eval (L (f z)) Q = 0) {p : ι → ℂ}
    (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous r → (∀ z, eval (f z) G = 0) → eval p G = 0) :
    ∃ z, ∃ a : ℂ, p = a • f z := by
  rcases eq_or_ne p 0 with rfl | p₀
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero 0)
  let φ (x : ℂ × (Fin g → ℂ)) : ι → ℂ := x.1 • f x.2
  have w464246 (x) : AnalyticAt ℂ φ x := analyticAt_fst.smul
    ((w605986 isOpen_univ h.differentiable.differentiableOn x.2 trivial).comp analyticAt_snd)
  have w305471 {x : ℂ × (Fin g → ℂ)} (hx : x.1 ≠ 0) : ∀ᶠ y in 𝓝 x, φ y ∈ φ '' {x | x.1 ≠ 0} :=
    (continuous_fst.continuousAt.eventually_ne hx).mono fun y hy => ⟨y, hy, rfl⟩
  have closed : closure (φ '' {x | x.1 ≠ 0}) ⊆ {x | ∃ z, ∃ a : ℂ, x = a • f z} :=
    closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact ⟨x.2, x.1, rfl⟩) h.w942095
  obtain ⟨w, hw⟩ := w602247 (τ := Option (Fin g)) (E := ℂ × (Fin g → ℂ)) (by simp [add_comm]) (r := r)
    (T := φ '' {x | x.1 ≠ 0}) (χ := fun _ : Unit => i)
    (by rintro _ ⟨x, hx, rfl⟩ c hc; exact ⟨(c * x.1, x.2), mul_ne_zero hc hx, mul_smul _ _ _⟩)
    (by
      rintro _ ⟨⟨c, z⟩, hc, rfl⟩
      refine ⟨φ, (c, z), w464246 _, rfl, w305471 hc, ?_⟩
      rintro ⟨a, t⟩ w573381
      rw [show fderiv ℂ φ (c, z) = _ from ((hasFDerivAt_fst (𝕜 := ℂ) (p := (c, z))).smul
        ((h.differentiable z).hasFDerivAt.comp (c, z) hasFDerivAt_snd)).fderiv] at w573381
      have e : c • fderiv ℂ f z t + a • f z = 0 := by simpa using w573381
      have ht : t = 0 := h.w808836 z t (c⁻¹ * -a) (by
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left e, inv_smul_smul₀ hc])
      have ha : a = 0 := by simpa [ht, h.ne_zero z] using e
      rw [ha, ht, Prod.mk_zero_zero])
    (fun _ => ⟨_, ⟨(1, 0), one_ne_zero, rfl⟩, by simpa [φ] using hi⟩)
    (fun q hq k => by
      obtain ⟨z, a, rfl⟩ := closed hq
      exact ⟨(a, z), left_ne_zero_of_mul (k ()), rfl⟩)
    (by
      rintro G _ ⟨x, hx, rfl⟩ hG _ ⟨y, -, rfl⟩
      exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun x => eval (φ x) G)
        (fun x _ => (AnalyticOnNhd.eval_mvPolynomial G _ trivial).comp (w464246 x)) isPreconnected_univ (z₀ := x) trivial
        ((tendsto_nhdsWithin_iff.2 ⟨(w464246 x).continuousAt, w305471 hx⟩).eventually hG) trivial)
    fun L => (dep L).imp fun Q k => ⟨k.1, k.2.1, by
      rintro _ ⟨x, -, rfl⟩
      rw [map_smul, w595962.w310208 k.2.1, k.2.2, mul_zero]⟩
  exact closed (w014385 hw p₀ fun G hG k =>
    hp G hG fun z => k _ ⟨(1, z), one_ne_zero, one_smul _ _⟩)

private theorem w100347.comp (h : w100347 f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : w100347 (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.w808836 z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem w955735 (h : w421579 Ω) (hM : M ≠ 0) (h₂ : Even M)
    (L : (w529675 (Fin g) M → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ)) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (w100696 g M) ∧ ∀ a, eval (L (v779970 M Ω a)) Q = 0 := by
  obtain ⟨R, hR, hi⟩ := v834990.w909738 (κ := Option (Fin g)) (((g + 1) * M ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hR
  refine v834990.w301379 (fun a => L (v779970 M Ω a)) hR hi fun hi => ?_
  have e := w884518.v728609 h h₂ hM (by positivity) (fun u => w884518.eval (x := fun a => L (v779970 M Ω a)) (w := 1)
    (fun v => by
      have e : (fun a => L (v779970 M Ω a) v) =
          ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => v779970 M Ω a b := by
        funext x
        rw [LinearMap.pi_apply_eq_sum_univ]
        simp [mul_comm]
      rw [e]
      exact Finset.sum_induction _ _ (fun _ _ => w884518.add) w884518.v665726 fun b _ =>
        (w884518.const _).mul (w727009 h h₂ b)) (hR u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem w158342 (h : w137641 Ω) (hM : M ≠ 0) (h₂ : Even M) {p : w935068 g M → ℂ}
    (hp : ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (w100696 g M) → (∀ z, eval (w304546 M Ω z) G = 0) →
      eval p G = 0) : ∃ z, ∃ a : ℂ, p = a • w304546 M Ω z := by
  obtain ⟨P, hP⟩ := w421579.w867373 h
  let L : (w529675 (Fin g) M → ℂ) ≃L[ℂ] (w529675 (Fin g) M → ℂ) := .piCongrRight fun b =>
    .unitsEquivAut ℂ (Units.mk0 (w855666 b) (w384488 _))
  have link (w) : ∃ (a : V (Fin g)) (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧ w443008 Ω a = (M : ℂ) • w ∧ v779970 M Ω a = c • w619250 M Ω w ∧
      w304546 M Ω ((M : ℂ) • w) = d • L (w619250 M Ω w) := by
    obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
    have e₁ : w443008 Ω ((M : ℝ) • a) = (M : ℂ) • w443008 Ω a := by rw [w371225, Complex.ofReal_natCast]
    have e₂ : v779970 M Ω ((M : ℝ) • a) = _ := Eq.trans (funext fun b => w791820 h _ b) (w421579.w176660 h M a)
    obtain ⟨d, d₀, hd⟩ := w637125 (M := M) h ((M : ℝ) • a)
    refine ⟨_, _, _, w384488 _, mul_ne_zero d₀ (w384488 (M ^ 2 * (w040329 a.1 ⬝ᵥ w443008 Ω a))), e₁, e₂,
      funext fun b => ?_⟩
    rw [← e₁, hd, e₂]
    change _ = _ * (w619250 M Ω (w443008 Ω a) b * w855666 b)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨w, a, rfl⟩ := ((w037338 h h₂ hM).comp L).v403105 (r := w100696 g M) (p := p)
    (fun A => (w955735 h hM h₂ (A ∘ₗ L.toLinearEquiv.toLinearMap)).imp fun Q k => ⟨k.1, k.2.1, fun w => by
      obtain ⟨a, c, -, c₀, -, -, e, -⟩ := link w
      have := k.2.2 a
      rw [e, map_smul, w595962.w310208 k.2.1] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c₀)⟩)
    fun G hG k => hp G hG fun z => by
      obtain ⟨-, -, d, -, -, -, -, e⟩ := link ((M : ℂ)⁻¹ • z)
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 hM)] at e
      rw [e, w595962.w310208 hG]
      exact mul_eq_zero_of_right _ (k _)
  obtain ⟨-, -, d, -, d₀, -, -, e⟩ := link w
  exact ⟨_, a * d⁻¹, by rw [e, mul_smul, inv_smul_smul₀ d₀]; rfl⟩

end w595962
