module
public import P.M24901
public import P.M58672
public import P.M67200
public import P.M03533
public import P.M68759
public import P.M71103
public import P.M17602

@[expose] public section

open Polynomial Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100
open w357961 w357961.w904492 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (f g : (ZMod p)[X]) (hfg : IsCoprime f g)
  (hδ : 1 ≤ w555703 f g)

theorem w671816 (ξ : w250134 p M) (a : ℝ) :
    (w591411 f g hfg hδ ξ).step a = w060953 f g hfg hδ (ξ.step a) := by
  simp [w591411]

theorem w382207 (ξ : w250134 p M) (s : OnePoint (w702044 p)) :
    (w591411 f g hfg hδ ξ).v892529 s = ξ.v892529 (v482624 f g s) := by
  ext a
  simp only [w628217.v892529, w671816]
  rfl

theorem w630726 (ξ : w250134 p M) :
    (w591411 f g hfg hδ ξ).v593690 ≤ (w555703 f g : ℝ≥0∞) * ξ.v593690 := by
  simp only [w628217.v593690, w671816]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun a => w648671 f g hfg hδ _

theorem w040199 {ξ : w250134 p M} (hξ : ξ.w106031) : (w591411 f g hfg hδ ξ).w106031 :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ) (w630726 f g hfg hδ ξ)

theorem w849521 {ξ : w250134 p M} (hξ : ξ.w106031) : (w591411 f g hfg hδ ξ).v201174 ≤ w555703 f g * ξ.v201174 := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ)
    (w630726 f g hfg hδ ξ)
  simpa [w628217.v201174, ENNReal.toReal_mul] using h

theorem w092496 {ξ : w250134 p M} (hξ : ξ.w106031) (s : OnePoint (w702044 p)) (z : M.F) :
    (w644355 f g s : ℝ) * w628217.v748064 (v482624 f g s) z ξ ≤ w628217.v748064 s ((w644355 f g s : ℝ≥0) • z) (w591411 f g hfg hδ ξ) := by
  have hl := w040767.w776798 ξ (v482624 f g s) z
  have hr := w040767.w776798 (w591411 f g hfg hδ ξ) s ((w644355 f g s : ℝ≥0) • z)
  have key : ∀ a, w560912.w965619 (fun S => (w644355 f g s : ℝ) * w775528.v748064 (v482624 f g s) z S) ξ a =
      (w644355 f g s : ℝ) * w560912.w965619 (w775528.v748064 (v482624 f g s) z) ξ a := by
    intro a
    simp only [w560912.w965619]
    split_ifs <;> ring
  have hl' : Integrable (w560912.w965619 (fun S => (w644355 f g s : ℝ) * w775528.v748064 (v482624 f g s) z S) ξ) :=
    (hl.const_mul (w644355 f g s : ℝ)).congr (ae_of_all _ fun a => (key a).symm)
  have htop : (w644355 f g s : ℝ) * w775528.v748064 (v482624 f g s) z (⊤ : w775528 (w143928.v254319 (w702044 p) p) M) =
      w775528.v748064 s ((w644355 f g s : ℝ≥0) • z) (⊤ : w775528 (w143928.v254319 (w702044 p) p) M) := by
    rw [w040767.w391850, w040767.w391850, w560912.w064075]
    simp
  unfold w628217.v748064
  rw [← w560912.w105663, w560912.w424210 hl', w560912.w424210 hr]
  refine integral_mono hl' hr fun a => ?_
  have h1 := w292702 f g hfg hδ (ξ.step a) s z
  simp only [w560912.w965619, w671816]
  split_ifs <;> linarith

include hfg hδ in
theorem w362494 (t : OnePoint (w702044 p)) : w465446 t (w206950 f) (w206950 g) ≠ 0 := by
  intro h0
  have hc : IsCoprime (w206950 f) (w206950 g) := hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (w702044 p)))
  have hF : (w206950 f).natDegree = f.natDegree := natDegree_map _
  have hG : (w206950 g).natDegree = g.natDegree := natDegree_map _
  have w795580 : (w206950 f).natDegree = 0 ∧ (w206950 g).natDegree = 0 := by
    induction t using OnePoint.rec with
    | infty =>
      have w918091 : w206950 f = 0 := h0
      rw [w918091] at hc ⊢
      exact ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hc)⟩
    | coe w =>
      have w918091 : w206950 g - C w * w206950 f = 0 := h0
      have w927910 : w206950 g = C w * w206950 f := sub_eq_zero.1 w918091
      have hu : IsUnit (w206950 f) := hc.isUnit_of_dvd' (dvd_refl _) ⟨C w, by rw [w927910, mul_comm]⟩
      have w029106 := natDegree_eq_zero_of_isUnit hu
      refine ⟨w029106, ?_⟩
      rw [w927910]
      exact Nat.le_zero.1 (w029106 ▸ natDegree_C_mul_le w _)
  have : w555703 f g = 0 := by
    unfold w555703
    rw [← hF, ← hG, w795580.1, w795580.2]
    rfl
  omega

include hfg hδ in
theorem w897477 (t : OnePoint (w702044 p)) : (v482624 f g ⁻¹' {t}).Finite := by
  have hq := w362494 f g hfg hδ t
  refine (((Polynomial.finite_setOf_isRoot hq).image ((↑) : w702044 p → OnePoint (w702044 p))).insert
    OnePoint.infty).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe v =>
    refine Set.mem_insert_of_mem _ ⟨v, ?_, rfl⟩
    have hs' : v455516 ((w206950 f).eval v) ((w206950 g).eval v) = t := hs
    show (w465446 t (w206950 f) (w206950 g)).IsRoot v
    induction t using OnePoint.rec with
    | infty =>
      unfold v455516 at hs'
      split_ifs at hs' with h
      · exact h
      · exact absurd hs' (OnePoint.coe_ne_infty _)
    | coe w =>
      unfold v455516 at hs'
      split_ifs at hs' with h
      · exact absurd hs' (OnePoint.infty_ne_coe _)
      · have hw : (w206950 g).eval v / (w206950 f).eval v = w := OnePoint.coe_injective hs'
        show (w206950 g - C w * w206950 f).eval v = 0
        rw [eval_sub, eval_mul, eval_C, ← hw, div_mul_cancel₀ _ h, sub_self]

include hfg hδ in
theorem w503206 : Tendsto (v482624 f g) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun t => w897477 f g hfg hδ t

theorem w698879 (ξ : w250134 p M) (u : M.F) :
    w530770 (w628217.w220534 _ u) (w591411 f g hfg hδ ξ) = w530770 (w628217.w220534 _ u) ξ := by
  haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have h1 := w628217.w784594 (w628217.w220534 (w143928.v254319 (w702044 p) p) u) (w591411 f g hfg hδ ξ)
  have h2 := (w628217.w784594 (w628217.w220534 (w143928.v254319 (w702044 p) p) u) ξ).comp (w503206 f g hfg hδ)
  simp only [w382207, w628217.w714518, Function.comp_def] at h1 h2
  exact tendsto_nhds_unique h1 h2

theorem w127160 (ξ : w250134 p M) : w225675 (w591411 f g hfg hδ ξ) = w225675 ξ := by
  unfold w591411
  exact (w560912.w023146 _ _ _ ξ ξ).2

end w920300.w209100
