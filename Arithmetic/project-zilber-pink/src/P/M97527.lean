import P.M74626

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.v461346
open Polynomial Filter Topology

variable {S : Type} [CommRing S] (ε : ℂ → S →+* ℂ)

theorem v811181 (h : ∀ a, ContDiffAt ℂ 1 (ε · a) 0) (w : ℂ) (P : S[X]) :
    ContDiffAt ℂ 1 (fun u : ℂ × ℂ => P.eval₂ (ε u.1) u.2) (0, w) := by
  induction P using Polynomial.induction_on' with
  | add p q a b => simp only [eval₂_add]; exact a.add b
  | monomial n a =>
    simp only [eval₂_monomial]
    exact (ContDiffAt.comp (0, w) (f := Prod.fst) (h a) contDiffAt_fst).mul (contDiffAt_snd.pow n)

theorem w309973 {z : ℂ} (h : ∀ a, DifferentiableAt ℂ (ε · a) z) {w : ℂ → ℂ} (hw : DifferentiableAt ℂ w z) (P : S[X]) :
    DifferentiableAt ℂ (fun z => P.eval₂ (ε z) (w z)) z := by
  induction P using Polynomial.induction_on' with
  | add p q a b => simp only [eval₂_add]; exact a.add b
  | monomial n a => simp only [eval₂_monomial]; exact (h a).mul (hw.pow n)

theorem v485831 (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ a, DifferentiableAt ℂ (ε · a) z) (P : S[X]) (w₀ : ℂ) (h0 : P.eval₂ (ε 0) w₀ = 0)
    (h1 : P.derivative.eval₂ (ε 0) w₀ ≠ 0) :
    ∃ w : ℂ → ℂ, w 0 = w₀ ∧ ∀ᶠ z in 𝓝 (0 : ℂ), P.eval₂ (ε z) (w z) = 0 ∧ DifferentiableAt ℂ w z := by
  have c := v811181 ε (fun a => (Complex.analyticAt_iff_eventually_differentiableAt.2 (h.mono fun z u => u a)).contDiffAt) w₀ P
  have d1 := HasFDerivAt.comp w₀ (f := fun w : ℂ => ((0 : ℂ), w)) (c.differentiableAt one_ne_zero).hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) w₀)
  have d2 := (P.map (ε 0)).hasDerivAt w₀
  simp only [derivative_map, eval_map] at d2
  have i : (fderiv ℂ (fun u : ℂ × ℂ => P.eval₂ (ε u.1) u.2) (0, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h1), by
      rw [d1.unique d2.hasFDerivAt]; ext; simp⟩
  refine ⟨c.implicitFunction one_ne_zero i, c.implicitFunction_apply_self one_ne_zero i, .and ?_ ?_⟩
  · exact (c.eventually_apply_implicitFunction one_ne_zero i).mono fun z u => u.trans h0
  · exact ((c.contDiffAt_implicitFunction one_ne_zero i).eventually (by simp)).mono fun z u => u.differentiableAt one_ne_zero

variable {T : Type} [CommRing T] [Algebra S T]
theorem ev {e : S →+* ℂ} {y : T →+* ℂ} (h : y.comp (algebraMap S T) = e) (a : T) (p : S[X]) :
    y (aeval a p) = p.eval₂ e (y a) := by rw [aeval_def, hom_eval₂, h]
theorem lift (P : StandardEtalePresentation S T) (e : S →+* ℂ) (w : ℂ) (h0 : P.f.eval₂ e w = 0) (h1 : P.g.eval₂ e w ≠ 0) :
    ∃ y : T →+* ℂ, y.comp (algebraMap S T) = e ∧ y P.x = w := by
  let := e.toAlgebra
  let y := (P.P.lift w ⟨h0, h1.isUnit⟩).comp P.equivRing.toAlgHom
  exact ⟨y.toRingHom, y.comp_algebraMap, (congrArg _ P.equivRing_x).trans (P.P.lift_X w ⟨h0, h1.isUnit⟩)⟩

theorem v817128 : w490219 := by
  intro S R _ _ φ ε x w368920 e h
  let := φ.toAlgebra
  have : Algebra.Etale S R := w368920
  have := RingHom.ker_isPrime x
  obtain ⟨f, w085608, ⟨⟨P⟩⟩⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := S) (RingHom.ker x)
  let x' : Localization.Away f →+* ℂ := IsLocalization.Away.lift f (Ne.isUnit (show x f ≠ 0 from w085608))
  have e1 : x'.comp (algebraMap R _) = x := IsLocalization.Away.lift_comp _ _
  have e2 : x'.comp (algebraMap S _) = ε 0 := by rw [IsScalarTower.algebraMap_eq S R, ← RingHom.comp_assoc, e1]; exact e
  obtain ⟨w, w579066, hw⟩ := v485831 ε h P.f (x' P.x) (by rw [← ev e2, P.hasMap.1, map_zero])
    (by rw [← ev e2]; exact (P.hasMap.isUnit_derivative_f.map x').ne_zero)
  have w586492 : ∀ᶠ z in 𝓝 (0 : ℂ), P.g.eval₂ (ε z) (w z) ≠ 0 :=
    (w309973 ε h.self_of_nhds hw.self_of_nhds.2 P.g).continuousAt.eventually_ne (by
      rw [w579066, ← ev e2]; exact (P.hasMap.2.map x').ne_zero)
  have : ∀ z, ∃ y : Localization.Away f →+* ℂ, (z = 0 → y = x') ∧ (P.f.eval₂ (ε z) (w z) = 0 → P.g.eval₂ (ε z) (w z) ≠ 0 →
      y.comp (algebraMap S _) = ε z ∧ y P.x = w z) := fun z => by
    by_cases c : z = 0
    · exact ⟨x', fun _ => rfl, fun _ _ => c ▸ ⟨e2, w579066.symm⟩⟩
    by_cases u : P.f.eval₂ (ε z) (w z) = 0 ∧ P.g.eval₂ (ε z) (w z) ≠ 0
    · exact (lift P _ _ u.1 u.2).imp fun y v => ⟨fun a => absurd a c, fun _ _ => v⟩
    · exact ⟨x', fun _ => rfl, fun a b => absurd ⟨a, b⟩ u⟩
  choose y w253539 w223984 using this
  refine ⟨fun z => (y z).comp (algebraMap R _), by rw [← e1, ← w253539 0 rfl], ?_⟩
  filter_upwards [h, (hw.and w586492).eventually_nhds] with z u v
  obtain ⟨⟨v1, v2⟩, v3⟩ := v.self_of_nhds
  refine ⟨by rw [← (w223984 z v1 v3).1, IsScalarTower.algebraMap_eq S R]; rfl, fun a => ?_⟩
  obtain ⟨p, n, q⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x (algebraMap R _ a)
  refine ((w309973 ε u v2 p).div ((w309973 ε u v2 P.g).pow n) (pow_ne_zero n v3)).congr_of_eventuallyEq (v.mono fun t s => ?_)
  obtain ⟨b, c⟩ := w223984 t s.1.1 s.2
  have := congrArg (y t) q
  rw [map_mul, map_pow, ev b, ev b, c] at this
  exact eq_div_of_mul_eq (pow_ne_zero n s.2) this

end w581521.w167885.v461346
