module
public import P.M28044
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace w387988.w875162
open MvPowerSeries
open scoped ContDiff

namespace v885640

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem v357307 (hf : f ∈ w112260) (z : Fin 2 → ℂ) : DifferentiableAt ℂ f z :=
  (hf z (Set.mem_univ _)).differentiableAt

theorem w856735 (hf : f ∈ w112260) (e : Fin 2 → ℂ) : (fun z => fderiv ℂ f z e) ∈ w112260 := fun z _ =>
  (ContinuousLinearMap.apply ℂ ℂ e).analyticAt _ |>.comp ((AnalyticOnNhd.fderiv hf) z (Set.mem_univ _))

theorem w868415 (hf : f ∈ w112260) (i : Fin 2) : w693501 i f ∈ w112260 := w856735 hf _

theorem w655789 (hf : f ∈ w112260) (i : Fin 2) (n : ℕ) : (w693501 i)^[n] f ∈ w112260 := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (w868415 hf i)

theorem w865339 (hf : f ∈ w112260) (hg : g ∈ w112260) (i : Fin 2) :
    w693501 i (f + g) = w693501 i f + w693501 i g := funext fun z => by
  simp [w693501, fderiv_add (v357307 hf z) (v357307 hg z)]

theorem w617282 (hf : f ∈ w112260) (c : ℂ) (i : Fin 2) : w693501 i (c • f) = c • w693501 i f :=
  funext fun z => by simp [w693501, fderiv_const_smul (v357307 hf z)]

theorem w286850 (hf : f ∈ w112260) (hg : g ∈ w112260) (i : Fin 2) :
    w693501 i (f * g) = w693501 i f * g + f * w693501 i g := funext fun z => by
  change fderiv ℂ (f * g) z _ = _
  rw [fderiv_mul (v357307 hf z) (v357307 hg z)]
  simp [w693501]
  ring

theorem w545242 (c : ℂ) (i : Fin 2) : w693501 i (fun _ => c) = 0 := funext fun z => by
  simp [w693501]

theorem w142138 (hf : f ∈ w112260) : w693501 0 (w693501 1 f) = w693501 1 (w693501 0 f) := by
  have second : ∀ (z : Fin 2 → ℂ) (e e' : Fin 2 → ℂ), fderiv ℂ (fun w => fderiv ℂ f w e) z e' = fderiv ℂ (fderiv ℂ f) z e' e :=
    fun z e e' => by
      rw [fderiv_clm_apply ((AnalyticOnNhd.fderiv hf z (Set.mem_univ _)).differentiableAt)
        (differentiableAt_const e)]
      simp
  funext z
  change fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 1 1)) z (Pi.single 0 1) =
    fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 0 1)) z (Pi.single 1 1)
  rw [second, second]
  exact ((hf z (Set.mem_univ _)).contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega _ _

theorem w566743 (hf : f ∈ w112260) (n : ℕ) :
    (w693501 1)^[n] (w693501 0 f) = w693501 0 ((w693501 1)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← w142138 hf, ih (w868415 hf 1),
      Function.iterate_succ_apply]

theorem v520641 (hf : f ∈ w112260) (hg : g ∈ w112260) (i : Fin 2) (n : ℕ) :
    (w693501 i)^[n] (f + g) = (w693501 i)^[n] f + (w693501 i)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, w865339 hf hg,
      ih (w868415 hf i) (w868415 hg i), Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem w265063 (hf : f ∈ w112260) (c : ℂ) (i : Fin 2) (n : ℕ) :
    (w693501 i)^[n] (c • f) = c • (w693501 i)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, w617282 hf, ih (w868415 hf i),
      Function.iterate_succ_apply]

theorem w005889 (y : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) (f : (Fin 2 → ℂ) → ℂ) :
    (w693501 i)^[n] (fun z => f (z + y)) = fun z => (w693501 i)^[n] f (z + y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext z
    simp [w693501, fderiv_comp_add_right]

end v885640

end w387988.w875162
