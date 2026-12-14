import Mathlib
import P.M82281
import P.M49813
import P.M05699
import P.M43182

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem w394664 (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → w396128 K v k ≤ w390714 K M v := by
  classical
  obtain ⟨d, w579870, w175572⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have w041014 : (d : K) ≠ 0 := Int.cast_ne_zero.mpr w579870
  have w745081 : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) w041014)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) w041014 • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := w854937 (v := v) (d • α₀) w745081 w175572
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [w396128, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have w119982 : (U : F ⊗[K] M) - 1 ∈ w502884 K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := w046310 (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact w283728 (d • α₀) (by omega) hs
  have hfix : v089970 K M F σ U = U := by
    rw [hUc]; exact w554598 σ _
  obtain ⟨w, -, hw⟩ := (w439852 (d • α₀) w745081 c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U w119982 hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩

end v349236

end w836705

end w507089

end v648205
