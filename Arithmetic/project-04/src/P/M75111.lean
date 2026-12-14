module
public import P.M81398
public import P.M11253
import P.M98598
import P.M64649
import P.M47382
import P.M47446
import P.M83996

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section Torsion

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def w940468 {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some x _ _ => x

private noncomputable def w225255 {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some _ y _ => y

private def w002237 {F : Type} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -(a / 4), -(b / 4)⟩

private lemma w513751 {F : Type} [Field F] (σ : F →+* ℂ) (a b : F) :
    (w002237 a b).map σ = w002237 (σ a) (σ b) := by
  ext <;> simp [w002237, map_div₀, map_ofNat]

private lemma w406286 (M : PeriodPair) :
    w266749 (w002237 M.g₂ M.g₃) M := by
  refine ⟨?_, ?_⟩ <;> simp only [w002237, c₄, c₆, b₂, b₄, b₆] <;> ring

end Torsion

open WeierstrassCurve WeierstrassCurve.Affine in
theorem w105160 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (M : PeriodPair) (hg₂ : IsAlgebraic ℚ M.g₂)
    (hg₃ : IsAlgebraic ℚ M.g₃) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v : Valuation K ℝ≥0), w026095 ι w K hK v ∧
      M.g₂ ∈ K ∧ M.g₃ ∈ K ∧ ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
        M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K := by
  have hF := w532041
  set E := IntermediateField.adjoin ℚ ({M.g₂, M.g₃} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro s (rfl | rfl)
    exacts [hg₂.isIntegral, hg₃.isIntegral])
  have : NumberField E := ⟨⟩
  let a : E := ⟨M.g₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨M.g₃, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let σ : E →+* ℂ := E.val.toRingHom
  set C := (w002237 a b).map σ with w517777
  have w794002 : C = w002237 M.g₂ M.g₃ := w513751 σ a b
  have hL : w266749 C M := w794002 ▸ w406286 M
  have hΔ : (w002237 a b).Δ ≠ 0 := by
    intro h
    apply ((w744110 hF) M).1
    have hC : C.Δ = 0 := by rw [w517777, WeierstrassCurve.map_Δ, h, map_zero]
    rw [w027482, hL.1, hL.2, ← hC]
    linear_combination -C.c_relation / 1728
  set T := {P : C.toAffine.Point | m • P = 0}
  have hT : T.Finite := w570929 hF hL hm
  have w553500 : ∀ P ∈ T, IsAlgebraic ℚ (w940468 P) ∧ IsAlgebraic ℚ (w225255 P) := by
    rintro (_ | ⟨x, y, h⟩) hP
    · exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
    · exact w216671 w352910 hF (w002237 a b) σ hΔ hm h hP
  set S := w940468 '' T ∪ w225255 '' T ∪ {M.g₂, M.g₃}
  have hS : S.Finite := ((hT.image _).union (hT.image _)).union (by simp)
  have w873088 : ∀ s ∈ S, IsAlgebraic ℚ s := by
    rintro s ((⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) | (rfl | rfl))
    exacts [(w553500 P hP).1, (w553500 P hP).2, hg₂, hg₃]
  obtain ⟨K, hK, v, hSK, w855606⟩ := w763244 ι w S hS w873088
  refine ⟨K, hK, v, w855606, hSK (by simp [S]), hSK (by simp [S]), fun z w917482 hz => ?_⟩
  obtain ⟨h, hP⟩ := w251174 hF hL hz
  have w790002 : w778996 C M z ∈ T := by
    change m • w778996 C M z = 0
    rw [← show w691310 hF hL z = w778996 C M z from rfl, ← map_nsmul, nsmul_eq_mul]
    exact (w827381 hF hL _).2 w917482
  have hx : w940468 (w778996 C M z) = M.weierstrassP z := by
    rw [hP]
    change w204964 C M z = _
    rw [w204964, w794002]
    simp [w002237, b₂]
  have hy : 2 * w225255 (w778996 C M z) = M.derivWeierstrassP z := by
    rw [hP]
    change 2 * w342006 C M z = _
    rw [w342006, w794002]
    simp [w002237]
    ring
  refine ⟨hx ▸ hSK (Or.inl (Or.inl ⟨_, w790002, rfl⟩)), hy ▸ K.mul_mem (ofNat_mem K 2) ?_⟩
  exact hSK (Or.inl (Or.inr ⟨_, w790002, rfl⟩))

end w387988.v622112
