import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w595574 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (G : Finset Kˣ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      w777038 K n L (G : Set Kˣ) := by
  classical
  let f : Polynomial K := ∏ u ∈ G, (Polynomial.X ^ n - Polynomial.C (u : K))
  let L := Polynomial.SplittingField f
  have : FiniteDimensional K L := inferInstance
  have : NumberField L := NumberField.of_module_finite K L
  have : Normal K L := Normal.of_isSplittingField f
  have w900837 : IsGalois K L := { to_normal := inferInstance }
  have w749051 : (f.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits f
  refine ⟨L, inferInstance, inferInstance, inferInstance, w900837, ?_, ?_⟩
  · intro u hu
    have hdvd : (Polynomial.X ^ n - Polynomial.C (u : K)) ∣ f :=
      Finset.dvd_prod_of_mem _ (by simpa using hu)
    have hs : ((Polynomial.X ^ n - Polynomial.C (u : K)).map (algebraMap K L)).Splits :=
      w749051.of_dvd (Polynomial.map_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ =>
        Polynomial.X_pow_sub_C_ne_zero hn _)) (Polynomial.map_dvd _ hdvd)
    have w795580 : ((Polynomial.X ^ n - Polynomial.C (u : K)).map (algebraMap K L)).degree ≠ 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.degree_X_pow_sub_C hn]
      exact_mod_cast hn.ne'
    obtain ⟨α, hα⟩ := hs.exists_eval_eq_zero w795580
    refine ⟨α, ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hα
    exact sub_eq_zero.mp hα
  · intro σ hσ
    have h : (σ : L →ₐ[K] L) = AlgHom.id K L := by
      refine AlgHom.ext_of_adjoin_eq_top (Polynomial.SplittingField.adjoin_rootSet f) ?_
      intro x hx
      rw [Polynomial.mem_rootSet] at hx
      have h2 := hx.2
      rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd, Finset.prod_eq_zero_iff] at h2
      obtain ⟨u, hu, w960908⟩ := h2
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at w960908
      exact hσ x ⟨u, by simpa using hu, sub_eq_zero.mp w960908⟩
    ext x
    exact DFunLike.congr_fun h x

end

end v648205.w538264.w107924
