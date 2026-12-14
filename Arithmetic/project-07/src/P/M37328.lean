module

public import P.M10332

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField Ideal
open scoped Valued

variable (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

private noncomputable def w713602 :
    AlgebraicClosure F →ₐ[F] AlgebraicClosure (w.adicCompletion F) :=
  IsAlgClosed.lift

private noncomputable def w712697 : AbsoluteValue (AlgebraicClosure F) ℝ where
  toFun x := spectralNorm (w.adicCompletion F) _ (w713602 F w x)
  map_mul' x y := by simp only [map_mul, ← spectralMulAlgNorm_def]
  nonneg' _ := spectralNorm_nonneg _
  eq_zero' x := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, spectralNorm_zero]⟩
    exact (map_eq_zero _).1 (eq_zero_of_map_spectralNorm_eq_zero h
      (Algebra.IsAlgebraic.isAlgebraic _))
  add_le' x y := by
    rw [map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans
      (max_le_add_of_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))

theorem w547844 : w246674 := by
  intro F _ _ w
  refine ⟨w712697 F w, absNorm w.asIdeal, fun x y ↦ ?_,
    mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w, fun x hx ↦ ?_⟩
  · change spectralNorm _ _ _ ≤ max (spectralNorm _ _ _) (spectralNorm _ _ _)
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · change spectralNorm _ _ _ = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F (w.adicCompletion F),
      spectralNorm_extends]
    have h0 : w.valuation F x ≠ 0 := by simpa using hx
    obtain ⟨n, hn⟩ : ∃ n : ℤ, w.valuation F x = WithZero.exp n :=
      ⟨_, (WithZero.exp_log h0).symm⟩
    have w472461 : -w698702 w x = n := by simp [w698702, hn]
    rw [w472461, show algebraMap F (w.adicCompletion F) x = FinitePlace.embedding w x from rfl,
      FinitePlace.norm_embedding', hn,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    push_cast
    rfl

end w387988
