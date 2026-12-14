module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma w370557 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) := by
  have h := Algebra.isInvariant_of_isGalois (𝓞 K) K L (𝓞 L)
  refine ⟨fun b hb ↦ h.1 b fun g ↦ ?_⟩
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L
  change algebraMap (𝓞 L) L (galRestrict (𝓞 K) K L (𝓞 L) g b) = _
  rw [algebraMap_galRestrict_apply]
  exact congrArg (algebraMap (𝓞 L) L) (hb g)

private lemma w477344 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : SMulCommClass (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) := by
  refine ⟨fun g r x ↦ FaithfulSMul.algebraMap_injective (𝓞 L) L ?_⟩
  change g (algebraMap (𝓞 L) L (r • x)) = algebraMap (𝓞 L) L (r • g • x)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L, AlgEquiv.commutes]
  rfl

theorem w811044 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (q : HeightOneSpectrum (𝓞 K)) (l : ℕ) (hl : l.Prime)
    (hq : Ideal.absNorm q.asIdeal = l) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) :
    ∃ σ : L ≃ₐ[K] L, w476782 l w σ := by
  have := w370557 (K := K) (L := L)
  have := w477344 (K := K) (L := L)
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) w.asIdeal
  have hcard : Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) = l := by
    rw [Ideal.under_def, hw, ← hq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have w613992 : ∀ y : 𝓞 L, σ • y - y ^ l ∈ w.asIdeal := fun y ↦ hcard ▸ hσ y
  refine ⟨σ, fun x hx ↦ ?_⟩
  obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.2
  have w274796 : σ • (d : 𝓞 L) ∉ w.asIdeal := fun h ↦ hd (w.isPrime.mem_of_pow_mem l (by
    have := sub_mem h (w613992 d)
    rwa [sub_sub_cancel] at this))
  have hz : σ • n * (d : 𝓞 L) ^ l - n ^ l * σ • (d : 𝓞 L) ∈ w.asIdeal := by
    have e : σ • n * (d : 𝓞 L) ^ l - n ^ l * σ • (d : 𝓞 L) =
        (σ • n - n ^ l) * (d : 𝓞 L) ^ l - n ^ l * (σ • (d : 𝓞 L) - (d : 𝓞 L) ^ l) := by ring
    rw [e]
    exact sub_mem (Ideal.mul_mem_right _ _ (w613992 n)) (Ideal.mul_mem_left _ _ (w613992 d))
  have hv1 : ∀ y : 𝓞 L, y ∉ w.asIdeal → w.valuation L (algebraMap (𝓞 L) L y) = 1 := fun y hy ↦ by
    rw [w.valuation_of_algebraMap, w.intValuation_eq_one_iff_mem_primeCompl]
    exact hy
  have hc : ∀ y : 𝓞 L, algebraMap (𝓞 L) L (σ • y) = σ (algebraMap (𝓞 L) L y) := fun _ ↦ rfl
  have key : (σ x - x ^ l) * (algebraMap (𝓞 L) L (σ • (d : 𝓞 L)) * algebraMap (𝓞 L) L (d : 𝓞 L) ^ l) =
      algebraMap (𝓞 L) L (σ • n * (d : 𝓞 L) ^ l - n ^ l * σ • (d : 𝓞 L)) := by
    have h1 : σ x * σ (algebraMap (𝓞 L) L d) = σ (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
    have h2 : (x * algebraMap (𝓞 L) L d) ^ l = algebraMap (𝓞 L) L n ^ l := by rw [hnd]
    simp only [map_sub, map_mul, map_pow, hc]
    linear_combination algebraMap (𝓞 L) L d ^ l * h1 - σ (algebraMap (𝓞 L) L d) * h2
  have w036682 := congrArg (w.valuation L) key
  rw [map_mul, map_mul, map_pow, hv1 _ w274796, hv1 _ hd, one_pow, mul_one, mul_one] at w036682
  rw [w036682, w.valuation_lt_one_iff_mem]
  exact hz

end w387988
