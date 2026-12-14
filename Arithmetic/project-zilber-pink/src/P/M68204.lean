module
public import P.M60457
import P.M97878

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)

private theorem w951555 {u : ℕ → ℕ} (h : (v921748.inf u).v364617 R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < (v921748.inf u).depth R := h.2.2 u rfl
  have lim := (h.2.1.w457222).1
  have w258697 := R.w513829.mono_left R.hU
  refine ⟨2 / (v921748.inf u).depth R, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pos)), R.hU S.w084376,
    w258697.eventually_ge_atTop 1] with i w463900 w605702 w513829
  have w632629 : (0 : ℝ) < R.J i := by linarith
  have w641148 : (v921748.inf u).depth R / 2 * R.J i < Real.log (u i) := (lt_div_iff₀ w632629).1 w463900
  have sq : (S.lam i : ℝ) ^ 2 ≤ R.J i := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w632629.le]
        norm_num
      _ ≤ R.J i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)
      _ = R.J i := Real.rpow_one _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith

private theorem w244647 : Nonempty (S.d.w157387 R.U (fun i => 2 ^ S.lam i ^ 2) S.lam) := by
  refine S.d.w740009 R.U R.hU _ S.lam (S.w838450.mono_left R.hU)
    ⟨1 / Real.log 2, .of_forall fun i => ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  rfl

theorem w170206 (u : ℕ → ℕ) : ∃ v : S.w537143, (v921748.inf u).v364617 R → v.v602443 ∧ w681553 u v := by
  by_cases h : (v921748.inf u).v364617 R
  · obtain ⟨c, hc⟩ := w951555 S h
    obtain ⟨P⟩ := S.d.w740009 R.U R.hU u S.lam (S.w838450.mono_left R.hU) ⟨c, hc⟩
    obtain ⟨ι, hι, w219048, val⟩ := w505266 P
    exact ⟨w396198 P ι, fun _ => ⟨w452220 hι w219048 val, w440124 hι val⟩⟩
  · obtain ⟨P⟩ := w244647 S
    exact ⟨w396198 P (w505266 P).choose, fun h' => absurd h' h⟩

end v232698

end w357961.w075803
