import Mathlib
import P.M65277
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private theorem w482801 {X ι : Type} (S : Subalgebra ℂ (X → ℂ)) (f : ι → S)
    (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P : S).1 x = MvPolynomial.eval (fun i => (f i).1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def w156797 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : Type}
    (D : Set E) (a : E → d → ℂ) (h0 : w314287) : Subalgebra ℂ (D → ℂ) where
  carrier := {s | ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ w073487 D a F ∧ ∀ w : D, s w = F w}
  mul_mem' := by
    rintro s t ⟨F, hF, w020604, w772004⟩ ⟨G, hG, aG, w659517⟩
    exact ⟨fun w => F w * G w, hF.mul hG, ((h0 E d D a).2.2.1 F G w020604 aG).2,
      fun w => by simp [w772004, w659517]⟩
  add_mem' := by
    rintro s t ⟨F, hF, w020604, w772004⟩ ⟨G, hG, aG, w659517⟩
    exact ⟨fun w => F w + G w, hF.add hG, ((h0 E d D a).2.2.1 F G w020604 aG).1,
      fun w => by simp [w772004, w659517]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, analyticOnNhd_const, ?_, fun w => rfl⟩
    simpa using (h0 E d D a).2.1 (MvPolynomial.C c)

private theorem w632559 {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : Type} {D : Set E} (a : E → d → ℂ) (h0 : w314287) (hD : IsOpen D)
    (hc : IsPreconnected D) : NoZeroDivisors (w156797 D a h0) := by
  refine ⟨fun {s t} hst => ?_⟩
  by_contra w713276
  push Not at w713276
  obtain ⟨hs, ht⟩ := w713276
  obtain ⟨F, hF, -, w772004⟩ := s.2
  obtain ⟨G, hG, -, w659517⟩ := t.2
  obtain ⟨w579066, hw0⟩ : ∃ w : D, F w ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Subtype.ext (funext fun w => by simp [w772004, h]))
  have w137131 : G =ᶠ[𝓝 (w579066 : E)] 0 := by
    filter_upwards [(hF w579066 w579066.2).continuousAt.eventually_ne hw0, hD.mem_nhds w579066.2] with w h1 h2
    have w728137 := congrFun (congrArg Subtype.val hst) ⟨w, h2⟩
    simp only [Subalgebra.coe_mul, Pi.mul_apply, w772004, w659517, ZeroMemClass.coe_zero, Pi.zero_apply,
      mul_eq_zero] at w728137
    exact w728137.resolve_left h1
  have w736210 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc w579066.2 w137131
  exact ht (Subtype.ext (funext fun w => by simpa [w659517] using w736210 w.2))

theorem w956035 : w773286 := by
  intro h0 E _ _ d κ D a ξ φ R hD hc ha hξ ⟨w579066, hw0, hR⟩ w432456
  classical
  have hdom := w632559 a h0 hD hc
  let coords : d → w156797 D a h0 := fun i =>
    ⟨fun w => a w i, fun w => a w i, ha i,
      by simpa using (h0 E d D a).2.1 (MvPolynomial.X i), fun _ => rfl⟩
  let w083519 : κ → w156797 D a h0 := fun k =>
    ⟨fun w => ξ w k, fun w => ξ w k, (hξ k).1, (hξ k).2, fun _ => rfl⟩
  let _ : Algebra (MvPolynomial d ℂ) (w156797 D a h0) :=
    (MvPolynomial.aeval coords).toRingHom.toAlgebra
  let point : D → w156797 D a h0 →+* ℂ := fun w =>
    (Pi.evalRingHom (fun _ : D => ℂ) w).comp (w156797 D a h0).val.toRingHom
  have w290885 : ∀ w x, point w x = x.1 w := fun _ _ => rfl
  have w160903 : ∀ w, (point w).comp (algebraMap (MvPolynomial d ℂ) _) =
      MvPolynomial.eval (a w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, w290885, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact w482801 _ coords P w
  have w480907 : ∀ w, (point w).comp (MvPolynomial.aeval w083519).toRingHom =
      MvPolynomial.eval (ξ w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, w290885, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact w482801 _ w083519 P w
  have w012739 : ∀ (w : D) (p : Polynomial (MvPolynomial d ℂ)) (x : w156797 D a h0),
      (Polynomial.aeval x p).1 w = w634623 p (a w) (x.1 w) := by
    intro w p x
    rw [← w290885, Polynomial.aeval_def, Polynomial.hom_eval₂, w160903, w634623, Polynomial.eval_map,
      w290885]
  have : Algebra.IsAlgebraic (MvPolynomial d ℂ) (w156797 D a h0) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨F, -, ⟨P, hP0, hP⟩, w772004⟩ := x.2
    refine ⟨P, hP0, Subtype.ext (funext fun w => ?_)⟩
    rw [w012739, w772004]
    exact hP w w.2
  set f := R.map (MvPolynomial.aeval w083519).toRingHom with hf
  have w375141 : ∀ w, f.map (point w) = R.map (MvPolynomial.eval (ξ w)) := fun w => by
    rw [hf, Polynomial.map_map, w480907]
  have w029106 : f ≠ 0 := by
    intro h
    apply hR
    rw [← w375141 ⟨w579066, hw0⟩, h, Polynomial.map_zero]
  obtain ⟨g, hg0, q, hq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := MvPolynomial d ℂ) w029106
  refine ⟨g, hg0, fun w hw => ?_⟩
  have w428092 := congrArg (fun p => (p.map (point ⟨w, hw⟩)).eval (φ w)) hq
  simp only [Polynomial.map_map, w160903, Polynomial.map_mul, Polynomial.eval_mul, w375141] at w428092
  rw [w634623, w428092]
  have := w432456 w hw
  rw [w634623] at this
  rw [this, zero_mul]

end w810138.w468798
