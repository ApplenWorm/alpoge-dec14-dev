import Mathlib
import P.M98368
import P.M56658

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polynomial
open scoped ContDiff

namespace w099071.P.w400059

open w099071.P

theorem w644850 {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_ <;>
  · apply ContinuousLinearMap.ext_ring
    simp [hc]

theorem w499549 (F : Polynomial v129527) (w253539 : ℂ) (hF : (F.map ev).rootMultiplicity w253539 = 1) :
    ∃ y : v129527, ev y = w253539 ∧ F.IsRoot y := by
  set p := F.map ev with w218842
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hF
    exact absurd hF (by norm_num)
  have w432456 : p.IsRoot w253539 := (rootMultiplicity_pos hp0).mp (by omega)
  have w197245 : (derivative p).eval w253539 ≠ 0 := fun h => by
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨w432456, h⟩
    omega
  choose g hg w295084 using fun j => (F.coeff j).2
  set d := F.natDegree
  set G : ℂ × ℂ → ℂ := fun v => ∑ j ∈ Finset.range (d + 1), g j v.1 * v.2 ^ j with w281082
  have w292498 : AnalyticAt ℂ G (0, w253539) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := ((0 : ℂ), w253539))
      (f := fun j (v : ℂ × ℂ) => g j v.1 * v.2 ^ j) (Finset.range (d + 1))
      (fun j _ => by
        have hfst : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) ((0 : ℂ), w253539) := analyticAt_fst
        exact ((hg j).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j))
    convert h using 1
    funext v
    simp [G, Finset.sum_apply]
  have w247319 : ∀ j, g j 0 = ev (F.coeff j) := fun j => by
    have w573381 : ev (F.coeff j) = Germ.valueRingHom ((F.coeff j : v129527) : w400965) := rfl
    rw [w573381, ← w295084 j]
    rfl
  have w736210 : ∀ y, G (0, y) = p.eval y := by
    intro y
    rw [eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, w247319 j]
  have w779249 : HasFDerivAt G (fderiv ℂ G (0, w253539)) (0, w253539) := w292498.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (0, y))
      (fderiv ℂ G (0, w253539) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w253539 :=
    w779249.comp w253539 (hasFDerivAt_prodMk_right (0 : ℂ) w253539)
  have hpd : HasFDerivAt (fun y => G (0, y))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((derivative p).eval w253539)) w253539 := by
    have w990265 : (fun y => G (0, y)) = fun y => p.eval y := funext w736210
    rw [w990265]
    exact (p.hasDerivAt w253539).hasFDerivAt
  have hinv : (fderiv ℂ G (0, w253539) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hcomp.unique hpd]
    exact w644850 w197245
  have hc : ContDiffAt ℂ ω G (0, w253539) := w292498.contDiffAt
  have w153357 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction w153357 hinv
  have w293929 : AnalyticAt ℂ ψ 0 := (hc.contDiffAt_implicitFunction w153357 hinv).analyticAt
  have w774950 : ψ 0 = w253539 := hc.implicitFunction_apply_self w153357 hinv
  have w333448 : ∀ᶠ x in 𝓝 (0 : ℂ), G (x, ψ x) = G (0, w253539) :=
    hc.eventually_apply_implicitFunction w153357 hinv
  have w137131 : G (0, w253539) = 0 := by rw [w736210]; exact w432456
  refine ⟨mk ψ w293929, w774950, ?_⟩
  have key : ((fun x => G (x, ψ x) : ℂ → ℂ) : w400965) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [w333448] with x hx
    rw [hx, w137131]
  have w354342 : ((fun x => G (x, ψ x) : ℂ → ℂ) : w400965) =
      ∑ j ∈ Finset.range (d + 1), ((g j : ℂ → ℂ) : w400965) * ((ψ : ℂ → ℂ) : w400965) ^ j := by
    have h := map_sum (Germ.coeRingHom (𝓝 (0 : ℂ))) (fun j => g j * ψ ^ j) (Finset.range (d + 1))
    simp only [map_mul, map_pow] at h
    refine Eq.trans ?_ h
    show ((fun x => G (x, ψ x) : ℂ → ℂ) : w400965) = (((∑ j ∈ Finset.range (d + 1), g j * ψ ^ j) : ℂ → ℂ) : w400965)
    congr 1
    funext x
    simp [G, Finset.sum_apply]
  show eval (mk ψ w293929) F = 0
  rw [eval_eq_sum_range]
  apply Subtype.ext
  show v129527.subtype (∑ j ∈ Finset.range (d + 1), F.coeff j * mk ψ w293929 ^ j) = v129527.subtype 0
  rw [map_sum, map_zero, ← key, w354342]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, w295084 j]
  rfl

end w099071.P.w400059

namespace w099071.P

theorem w386771 : w047994 := w400059.w499549

end w099071.P
