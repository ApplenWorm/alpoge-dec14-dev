module
public import P.M48077

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open w439130.V.v801307 NumberField Module w351061

namespace w992108

variable {F ζ : Type} [Field F] [NumberField F]

def w127927 (z : ζ → F) : Ideal (𝓞 F) where
  carrier := {x | ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i}
  zero_mem' i := ⟨0, by simp⟩
  add_mem' {a b} ha hb i := by
    obtain ⟨y, hy⟩ := ha i
    obtain ⟨y', hy'⟩ := hb i
    exact ⟨y + y', by push_cast; linear_combination hy + hy'⟩
  smul_mem' c {a} ha i := by
    obtain ⟨y, hy⟩ := ha i
    exact ⟨c * y, by simp only [smul_eq_mul]; push_cast; linear_combination (c : F) * hy⟩

omit [NumberField F] in
theorem w293344 {z : ζ → F} {x : 𝓞 F} :
    x ∈ w127927 z ↔ ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i := Iff.rfl

theorem v184600 (N : ℕ) :
    Ideal.absNorm (Ideal.span {(N : 𝓞 F)}) = N ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton]
  have h : (N : 𝓞 F) = algebraMap ℤ (𝓞 F) (N : ℤ) := by simp
  rw [h, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp [Int.natAbs_pow]

theorem w815677 {I : Ideal (𝓞 F)} {N : ℕ} (hN : 0 < N) (hI : (N : 𝓞 F) ∈ I) :
    Real.log (Ideal.absNorm I) ≤ finrank ℚ F * Real.log N := by
  have hdvd : Ideal.absNorm I ∣ N ^ finrank ℚ F := by
    rw [← v184600]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hI)
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_dvd_of_pos hdvd (pow_pos hN _)
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hpos)
  exact_mod_cast Nat.le_of_dvd (pow_pos hN _) hdvd

theorem w457316 (w : FinitePlace F) {N y : 𝓞 F} (hN : N ≠ 0)
    (hy : w (y : F) ≤ w (N : F)) :
    w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal (Ideal.span {N}) ∣ Ideal.span {y} := by
  set P := w.maximalIdeal.asIdeal
  by_cases hy0 : y = 0
  · rw [hy0, Ideal.span_singleton_eq_bot.2 rfl, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  refine (pow_dvd_pow P ?_).trans (pow_multiplicity_dvd P (Ideal.span {y}))
  have hA : (1 : ℝ) < Ideal.absNorm P := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hwy := w.apply_mul_absNorm_pow_eq_one hy0
  have w627839 := w.apply_mul_absNorm_pow_eq_one hN
  rw [eq_inv_of_mul_eq_one_left hwy, eq_inv_of_mul_eq_one_left w627839,
    inv_le_inv₀ (by positivity) (by positivity)] at hy
  exact (pow_le_pow_iff_right₀ hA).1 hy

theorem w929896 (w : FinitePlace F) {N : 𝓞 F} (hN : N ≠ 0) (y : ζ → 𝓞 F)
    (hy : ∀ i, w (y i : F) ≤ w (N : F)) :
    ∃ s : 𝓞 F, w (s : F) = 1 ∧ ∀ i, ∃ t : 𝓞 F, s * y i = N * t := by
  set P := w.maximalIdeal.asIdeal
  set e := multiplicity P (Ideal.span {N})
  obtain ⟨Q, hQ⟩ := pow_multiplicity_dvd P (Ideal.span {N})
  have hQP : ¬ Q ≤ P := by
    intro hle
    have hdvd : P ^ (e + 1) ∣ Ideal.span {N} := by
      rw [hQ, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hle)
    have hunit : ¬ IsUnit P := by
      rw [Ideal.isUnit_iff]
      exact w.maximalIdeal.isPrime.ne_top
    have w713276 : Ideal.span {N} ≠ 0 := by
      rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
      exact hN
    have := (FiniteMultiplicity.of_not_isUnit hunit w713276).le_multiplicity_of_pow_dvd hdvd
    omega
  obtain ⟨s, w034466, hsP⟩ := SetLike.not_le_iff_exists.1 hQP
  refine ⟨s, ?_, fun i => ?_⟩
  · rw [← w.norm_embedding_eq]
    exact (NumberField.FinitePlace.norm_eq_one_iff_notMem F w.maximalIdeal s).2 hsP
  · have w883883 : y i ∈ P ^ e := Ideal.dvd_span_singleton.1 (w457316 w hN (hy i))
    have hmem : s * y i ∈ Ideal.span {N} := by
      rw [hQ, mul_comm (P ^ e)]
      exact Ideal.mul_mem_mul w034466 w883883
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨t, by rw [← ht, mul_comm]⟩

end w992108

open w992108 in
theorem w145290 : w992108 := by
  intro common F ζ _ _ _ z
  obtain ⟨N, y, hN, w463900, hy⟩ := common F ζ z
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have w595136 : (N : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hmem : (N : 𝓞 F) ∈ w127927 z := fun i => ⟨y i, by rw [(hy i).1]; simp⟩
  refine ⟨w127927 z, (Submodule.ne_bot_iff _).2 ⟨_, hmem, w595136⟩, fun x hx => w293344.1 hx, ?_, ?_⟩
  · calc Real.log (Ideal.absNorm (w127927 z)) ≤ finrank ℚ F * Real.log N := w815677 hN hmem
      _ ≤ finrank ℚ F * (finrank ℚ F * ∑ i, ht (z i)) :=
        mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
      _ = (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := by ring
  · intro w hw
    have hle : ∀ i, w (y i : F) ≤ w ((N : 𝓞 F) : F) := fun i => by
      rw [(hy i).1, map_mul]
      push_cast
      exact mul_le_of_le_one_right (apply_nonneg _ _) (hw i)
    obtain ⟨s, hs, ht⟩ := w929896 w w595136 y hle
    refine ⟨s, fun i => ?_, hs⟩
    obtain ⟨t, hst⟩ := ht i
    refine ⟨t, mul_left_cancel₀ hNF ?_⟩
    have h := congrArg (algebraMap (𝓞 F) F) hst
    have hyi : algebraMap (𝓞 F) F (y i) = N * z i := (hy i).1
    simp only [map_mul, map_natCast, hyi] at h
    show (N : F) * algebraMap (𝓞 F) F t = N * (algebraMap (𝓞 F) F s * z i)
    linear_combination -h

end w439130.v262029.w487073.v631890
