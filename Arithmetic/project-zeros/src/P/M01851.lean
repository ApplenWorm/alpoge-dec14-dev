module

public import P.M45387

@[expose] public section

namespace w920300.v335278.w149180

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

namespace v089376

theorem w106563 (g : Gal(M/K)) (a : 𝓞 K) :
    g • algebraMap (𝓞 K) (𝓞 M) a = algebraMap (𝓞 K) (𝓞 M) a := by
  apply RingOfIntegers.ext
  change g (algebraMap K M (a : K)) = algebraMap K M (a : K)
  exact g.commutes _

def w549681 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) :=
  (τ • x.1, τ * x.2 * τ⁻¹)

theorem w848790 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    w549681 τ⁻¹ (w549681 τ x) = x := by
  refine Prod.ext (inv_smul_smul τ x.1) ?_
  change τ⁻¹ * (τ * x.2 * τ⁻¹) * τ⁻¹⁻¹ = x.2
  group

theorem w613303 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    w549681 τ (w549681 τ⁻¹ x) = x := by
  refine Prod.ext (smul_inv_smul τ x.1) ?_
  change τ * (τ⁻¹ * x.2 * τ⁻¹⁻¹) * τ⁻¹ = x.2
  group

def w002733 (τ : Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) ≃ Ideal (𝓞 M) × Gal(M/K) where
  toFun := w549681 τ
  invFun := w549681 τ⁻¹
  left_inv := w848790 τ
  right_inv := w613303 τ

theorem w418520 [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {y : Ideal (𝓞 L) × Gal(L/K)} (τ : Gal(M/K)) {x : Ideal (𝓞 M) × Gal(M/K)}
    (hx : x ∈ w561177 M v j y) :
    w549681 τ x ∈ w561177 M v j (v163401 L τ • y.1, v163401 L τ * y.2 * (v163401 L τ)⁻¹) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
  subst h4
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (τ • x.1).IsPrime
    exact (Ideal.IsPrime.smul_iff τ).2 h1
  · ext a
    change algebraMap (𝓞 K) (𝓞 M) a ∈ τ • x.1 ↔ a ∈ v.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, w106563, ← h2, Ideal.mem_comap]
  · intro z
    change (τ * x.2 * τ⁻¹) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ τ • x.1
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← mul_smul]
    have hg : τ⁻¹ * (τ * x.2 * τ⁻¹) = x.2 * τ⁻¹ := by group
    rw [hg, mul_smul]
    exact h3 _
  · change (Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) (τ • x.1), v163401 L (τ * x.2 * τ⁻¹)) =
      (v163401 L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1, v163401 L τ * v163401 L x.2 * (v163401 L τ)⁻¹)
    refine Prod.ext ?_ ?_
    · ext b
      change algebraMap (𝓞 L) (𝓞 M) b ∈ τ • x.1 ↔ b ∈ v163401 L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Ideal.mem_comap, ← map_inv, w424551]
    · change v163401 L (τ * x.2 * τ⁻¹) = v163401 L τ * v163401 L x.2 * (v163401 L τ)⁻¹
      rw [map_mul, map_mul, map_inv]

end v089376

open v089376 in
theorem w410927 [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) (τ : Gal(M/K)) :
    (w561177 M v j (v163401 L τ • y.1, v163401 L τ * y.2 * (v163401 L τ)⁻¹)).ncard =
      (w561177 M v j y).ncard := by
  have hS : w561177 M v j y =
      w002733 τ ⁻¹' w561177 M v j (v163401 L τ • y.1, v163401 L τ * y.2 * (v163401 L τ)⁻¹) := by
    ext x
    constructor
    · intro hx
      exact w418520 τ hx
    · intro hx
      have hx' : w549681 τ x ∈ w561177 M v j (v163401 L τ • y.1, v163401 L τ * y.2 * (v163401 L τ)⁻¹) := hx
      have h := w418520 τ⁻¹ hx'
      have hy : ((v163401 L τ⁻¹ • (v163401 L τ • y.1, v163401 L τ * y.2 * (v163401 L τ)⁻¹).1,
          v163401 L τ⁻¹ * (v163401 L τ • y.1, v163401 L τ * y.2 * (v163401 L τ)⁻¹).2 * (v163401 L τ⁻¹)⁻¹) :
            Ideal (𝓞 L) × Gal(L/K)) = y := by
        rw [map_inv]
        refine Prod.ext (inv_smul_smul (v163401 L τ) y.1) ?_
        change (v163401 L τ)⁻¹ * (v163401 L τ * y.2 * (v163401 L τ)⁻¹) * (v163401 L τ)⁻¹⁻¹ = y.2
        group
      rw [w848790, hy] at h
      exact h
  rw [hS, Set.ncard_preimage_of_injective_subset_range (w002733 τ).injective
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

end w920300.v335278.w149180
