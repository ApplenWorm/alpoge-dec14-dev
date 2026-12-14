import P.M60607
import P.M86570
import P.M04459
import P.M37848
import P.M29906
import P.M64154

namespace w595962.v240081.w194368

open w242173.K w123946 Matrix w807688 NumberField Height Module CategoryTheory AlgebraicGeometry w544855 Filter MonObj
open w630365 (w186652 w864268)
open w630365.w864268

variable {K : w186652} {A : w864268 K} {m : ℕ}

theorem w465219 [NumberField K] (A : w864268 K) : ∃ m, Nonempty (A.w874488 m) := by
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (w340002 →+* ℂ) := ⟨(IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, h⟩ := w443046.2 K A.w521366.w944370 ε
  obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
  exact ⟨m, ⟨⟨X.w961102.1, X.w961102.2, X.w961102.3, X.w961102.4, X.w961102.5, X.w961102.6, X.w961102.7, X.w961102.8⟩⟩⟩

theorem w506643 (P : A.v801307) : v577469 P ⊆ w324889 P := by
  rintro _ ⟨j, rfl⟩
  have := A.proper
  have := A.integral
  have : IsCommMonObj A.toGrp.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  refine ⟨(𝟙 A.toGrp) ^ j, ?_⟩
  show P ≫ ((𝟙 A.toGrp) ^ j).hom.hom = P ^ j
  rw [Grp.Hom.hom_hom_zpow, GrpObj.comp_zpow]
  rfl

def v724479 (X : A.w874488 m) : v209447 A.X (Fin m) := ⟨X.1, X.2, X.3, X.4, X.5, X.6, X.7, X.8⟩

theorem w238298 {X : A.w874488 m} {P : A.v801307} {y y' : Fin m → K}
    (hy : X.w457520 P y) (hy' : X.w457520 P y') : ∃ c : K, c ≠ 0 ∧ y = c • y' := by
  obtain ⟨j, h₁, h₂, h₃⟩ := hy'
  obtain ⟨i, g₁, g₂, g₃⟩ := hy
  have w511638 : (v724479 X).w588642 P.left y := ⟨i, g₁, g₂.isUnit, g₃⟩
  obtain ⟨u, e⟩ := v209447.w588642.w667821 (v724479 X) w511638 j
  have unit := u.1 h₁
  refine ⟨y j / y' j, div_ne_zero unit.ne_zero h₂, funext fun l => ?_⟩
  rw [e unit l, Pi.smul_apply, smul_eq_mul, h₃ l, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ h₂]
  rfl

theorem w220391 (X : A.w874488 m) (P : A.v801307) : ∃ y, X.w457520 P y := by
  obtain ⟨y, j, h₁, h₂, h₃⟩ := (v724479 X).w360555 P.left
  exact ⟨y, j, h₁, h₂.ne_zero, h₃⟩

theorem w726306 [NumberField K] (X : A.w874488 m) {P : A.v801307} {y : Fin m → K}
    (hy : X.w457520 P y) : X.v319926 P = logHeight y / finrank ℚ K := by
  have : {t | ∃ y', X.w457520 P y' ∧ t = logHeight y' / finrank ℚ K} = {logHeight y / finrank ℚ K} := by
    ext t
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨c, c₀, rfl⟩ := w238298 hy' hy
      rw [Set.mem_singleton_iff, logHeight_smul_eq_logHeight _ c₀]
    · rintro rfl
      exact ⟨y, hy, rfl⟩
  rw [w874488.v319926, this, csInf_singleton]

theorem w353915 : w630365.w307725 1 fun A => ∃ P : A.v801307, IsDense (v577469 P) := by
  obtain ⟨K, _, A, σ, m, X, P, hP⟩ := w926980 16 (by decide) dvd_rfl
  refine ⟨K, ‹_›, ⟨Grp.mk A.X, A.proper, A.integral⟩, X.dim_eq, P.hom, fun O hO => ?_⟩
  obtain ⟨j, hj⟩ := hP O hO
  refine ⟨_, ⟨(j : ℤ), rfl⟩, ?_⟩
  show ⊤ ≤ (P.hom ^ (j : ℤ)).left ⁻¹ᵁ O
  rw [zpow_natCast]
  exact hj

end w595962.v240081.w194368
