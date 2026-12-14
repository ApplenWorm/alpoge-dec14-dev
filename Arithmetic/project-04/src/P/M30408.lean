module
public import P.M39924
public import P.M62728

@[expose] public section

namespace w387988.v622112


open w351061 IsDedekindDomain NumberField
open scoped NNReal

private lemma w330529 {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (w' : HeightOneSpectrum (𝓞 M')) :
    0 < w191320 (F := M) w' :=
  w'.asIdeal.ramificationIdx_pos (𝓞 M)

theorem w023845 {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (κ' : M' →+* ℂ) (w : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (hw : w262961 w' w) :
    ∃ v' : Valuation κ'.fieldRange ℝ≥0,
      w026095 (κ'.comp (algebraMap M M')) w κ'.fieldRange
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' ∧
      ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
        (2 : ℝ≥0) ^ (-(w698702 w' y : ℝ) / w191320 (F := M) w') := by
  have he : 0 < w191320 (F := M) w' := w330529 w'
  set e := w191320 (F := M) w' with w878028
  have hr : (1 : ℝ≥0) < 2 ^ ((e : ℝ)⁻¹) :=
    NNReal.one_lt_rpow (by norm_num) (by positivity)
  let v₀ : Valuation M' ℝ≥0 := (w'.valuation M').map
    (WithZeroMulInt.toNNReal (zero_lt_one.trans hr).ne')
    (WithZeroMulInt.toNNReal_strictMono hr).monotone
  let v' : Valuation κ'.fieldRange ℝ≥0 :=
    v₀.comap (κ'.rangeRestrictFieldEquiv.symm : κ'.fieldRange →+* M')
  have key : ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
      (2 : ℝ≥0) ^ (-(w698702 w' y : ℝ) / e) := by
    intro y hy
    have hsymm : κ'.rangeRestrictFieldEquiv.symm ⟨κ' y, y, rfl⟩ = y := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    have w573381 : w'.valuation M' y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    simp only [v', v₀, Valuation.comap_apply, RingHom.coe_coe, hsymm, Valuation.map_apply]
    rw [WithZeroMulInt.toNNReal_neg_apply _ w573381, WithZero.toAdd_unzero_eq_log w573381,
      ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    simp only [w698702, Int.cast_neg, neg_neg]
    field_simp
  refine ⟨v', fun x hx => ?_, key⟩
  have hx' : algebraMap M M' x ≠ 0 := (map_ne_zero _).2 hx
  change v' ⟨κ' (algebraMap M M' x), algebraMap M M' x, rfl⟩ = _
  rw [key _ hx', w835629 hw, ← w878028, ← NNReal.rpow_intCast]
  congr 1
  push_cast
  field_simp

theorem w762429 {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Field M'] [NumberField M'] [Algebra L M] [Algebra M M'] [Algebra L M'] [IsScalarTower L M M']
    (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M)) (w' : HeightOneSpectrum (𝓞 M'))
    (h₁ : w262961 w' w'') (h₂ : w262961 w'' w) :
    w191320 (F := L) w' = w191320 (F := M) w' * w191320 (F := L) w'' := by
  have : w'.asIdeal.LiesOver w''.asIdeal := ⟨h₁.symm⟩
  rw [w191320, w191320, w191320, mul_comm]
  exact Ideal.ramificationIdx_tower (R := 𝓞 L) w''.asIdeal w'.asIdeal

end w387988.v622112
