import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

theorem w776525 (k : Type) [Field k] (f : k⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative k f).coeff n = ((n + 1 : ℤ) : k) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

theorem w195601 (k : Type) [Field k] (p : PowerSeries k) :
    LaurentSeries.derivative k (p : k⸨X⸩) =
      ((PowerSeries.derivative (R := k) p : PowerSeries k) : k⸨X⸩) := by
  ext n
  rw [w776525, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases h : n < 0
  · simp only [h, ite_true]
    by_cases h' : n + 1 < 0
    · simp only [h', ite_true, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this]; simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    have h' : ¬ ((m : ℤ) + 1 < 0) := by omega
    simp only [h, h', ite_false, PowerSeries.coeff_derivative]
    have hm : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [hm, Int.natAbs_natCast]
    push_cast
    ring

theorem w743305 (k : Type) [Field k] (m : ℤ) (f : k⸨X⸩) :
    LaurentSeries.derivative k (HahnSeries.single m (1 : k) * f) =
      (m : k) • (HahnSeries.single (-1) (1 : k) * (HahnSeries.single m (1 : k) * f)) +
        HahnSeries.single m (1 : k) * LaurentSeries.derivative k f := by
  ext n
  simp only [w776525, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_smul,
    HahnSeries.coeff_single_mul, one_mul, smul_eq_mul]
  have e1 : n - -1 - m = n + 1 - m := by ring
  have e2 : n - m + 1 = n + 1 - m := by ring
  rw [e1, e2]
  push_cast
  ring

theorem w727607 : v728262 := by
  intro k _
  have hl : ∀ f g : k⸨X⸩, LaurentSeries.derivative k (f * g) =
      f • LaurentSeries.derivative k g + g • LaurentSeries.derivative k f := by
    intro f g
    rw [smul_eq_mul, smul_eq_mul]
    have key : ∀ (a b : ℤ) (P Q : PowerSeries k),
        LaurentSeries.derivative k ((HahnSeries.single a (1 : k) * (P : k⸨X⸩)) *
            (HahnSeries.single b (1 : k) * (Q : k⸨X⸩))) =
          (HahnSeries.single a (1 : k) * (P : k⸨X⸩)) *
              LaurentSeries.derivative k (HahnSeries.single b (1 : k) * (Q : k⸨X⸩)) +
            (HahnSeries.single b (1 : k) * (Q : k⸨X⸩)) *
              LaurentSeries.derivative k (HahnSeries.single a (1 : k) * (P : k⸨X⸩)) := by
      intro a b P Q
      have hs : (HahnSeries.single (a + b) (1 : k) : k⸨X⸩) =
          HahnSeries.single a (1 : k) * HahnSeries.single b (1 : k) := by
        rw [HahnSeries.single_mul_single, mul_one]
      have e : (HahnSeries.single a (1 : k) * (P : k⸨X⸩)) *
          (HahnSeries.single b (1 : k) * (Q : k⸨X⸩)) =
          HahnSeries.single (a + b) (1 : k) * ((P * Q : PowerSeries k) : k⸨X⸩) := by
        rw [hs, PowerSeries.coe_mul]; ring
      rw [e, w743305, w743305, w743305, w195601, w195601, w195601,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul,
        PowerSeries.coe_mul, PowerSeries.coe_mul, ← HahnSeries.C_mul_eq_smul,
        ← HahnSeries.C_mul_eq_smul,
        ← HahnSeries.C_mul_eq_smul, hs, Int.cast_add, map_add]
      ring
    have h := key f.order g.order f.powerSeriesPart g.powerSeriesPart
    rwa [f.single_order_mul_powerSeriesPart, g.single_order_mul_powerSeriesPart] at h
  refine ⟨Derivation.mk'
    (@LinearMap.mk k k _ _ (RingHom.id k) k⸨X⸩ k⸨X⸩ _ _ Algebra.toModule HahnSeries.instModule
      ⟨LaurentSeries.derivative k, fun f g => map_add (LaurentSeries.derivative k) f g⟩
      fun c f => ?_) hl, fun f => rfl⟩
  rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_mul_eq_smul]
  exact map_smul (LaurentSeries.derivative k) c f

end w439130.w705092.w113691
