module
public import P.M46962

@[expose] public section

namespace w439130.w250134.w453766

open NumberField Module FractionalIdeal
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {E : Type} [AddCommGroup E] [Module K E]
  [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]

private def w036980 (M : Submodule (𝓞 K) E) (f : E) : Submodule (𝓞 K) K :=
  M.comap ((LinearMap.toSpanSingleton K E f).restrictScalars (𝓞 K))

omit [NumberField K] in
private lemma w244738 {M : Submodule (𝓞 K) E} {f : E} {a : K} :
    a ∈ w036980 M f ↔ a • f ∈ M :=
  Iff.rfl

private lemma w747773 [FiniteDimensional K E] (hden : w134527)
    {M : Submodule (𝓞 K) E} {f : E} (hM : M.FG) (hf : f ≠ 0) :
    IsFractional (𝓞 K)⁰ (w036980 M f) := by
  set b := finBasis K E
  obtain ⟨n, hn, hint⟩ := hden K E M b hM
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hf)
  obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (𝓞 K)⁰ ((n : K) * b.repr f j)
  simp only at huv
  have w143865 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : algebraMap (𝓞 K) K u ≠ 0 := by
    rw [← huv]
    exact mul_ne_zero (mul_ne_zero w143865 hj) (by simp)
  refine ⟨u, mem_nonZeroDivisors_of_ne_zero (by simpa using hu), fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := IsIntegralClosure.isIntegral_iff (A := 𝓞 K).mp
    (hint _ (w244738.mp ha) j)
  refine ⟨x * v, ?_⟩
  rw [map_mul, hx, Algebra.smul_def, ← huv, map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

theorem w126953 : w143869 := by
  intro hden K _ _ E _ _ _ _ _ M f hM hfM hf
  set A : FractionalIdeal (𝓞 K)⁰ K := ⟨w036980 M f, w747773 hden hM hf⟩
  have hmem : ∀ a : K, a ∈ A ↔ a • f ∈ M := fun _ => w244738
  have h1 : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ A := by
    rw [FractionalIdeal.one_le, hmem, one_smul]
    exact hfM
  have hA : A ≠ 0 := by
    rintro h
    rw [h, FractionalIdeal.one_le, FractionalIdeal.mem_zero_iff] at h1
    exact one_ne_zero h1
  have h2 : A⁻¹ ≤ 1 := by simpa using inv_anti_mono one_ne_zero hA h1
  obtain ⟨J, w513829⟩ := le_one_iff_exists_coeIdeal.mp h2
  have w632629 : J ≠ ⊥ := by
    rintro rfl
    exact inv_ne_zero hA (by simpa using w513829.symm)
  refine ⟨Units.mk0 A hA, Ideal.absNorm J, hmem,
    Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr w632629), ?_, fun a ha => ?_⟩
  · rw [Units.val_mk0, ← coeIdeal_absNorm (K := K), w513829, ← map_mul, inv_mul_cancel₀ hA, map_one]
  · have hI : (Ideal.absNorm J : K) ∈ A⁻¹ := by
      rw [← w513829, ← map_natCast (algebraMap (𝓞 K) K)]
      exact mem_coeIdeal_of_mem _ (Ideal.absNorm_mem J)
    obtain ⟨x, hx⟩ := (mem_one_iff _).mp (inv_mul_cancel₀ hA ▸ mul_mem_mul hI ha)
    exact hx ▸ RingOfIntegers.isIntegral_coe x

end w439130.w250134.w453766
