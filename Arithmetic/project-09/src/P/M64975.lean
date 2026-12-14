module
public import P.M18985

@[expose] public section

noncomputable section
namespace w439130.V.v756704
open NumberField Module

namespace w658825

variable {F : Type} [Field F] [NumberField F]

def w793876 (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem w845922 (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ w793876 w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

theorem w028643 (w : FinitePlace F) :
    w793876 w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (w845922 w _).1 (Ideal.absNorm_mem _)

theorem v142292 (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem w169544 (w : FinitePlace F) : (w793876 w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) (w793876 w)).resolve_right ?_
  intro h
  have := w028643 w
  rw [h, zero_dvd_iff] at this
  exact absurd this (v142292 w).ne_bot

theorem w542878 (w : FinitePlace F) : w793876 w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (by have := v142292 w; omega) (w028643 w)

theorem w079827 (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)
  simpa using h

theorem w401058 (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((w793876 w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (w793876 w : ℤ) := Nat.prime_iff_prime_int.mp (w169544 w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(w793876 w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using (w845922 w (w793876 w)).2 dvd_rfl)
  have w428092 : (Ideal.span {(w793876 w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((w793876 w : ℕ) : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have w713276 : (Ideal.span {(w793876 w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [w428092, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (w169544 w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ w713276, w428092]

theorem w012371 (w : FinitePlace F) :
    w (w793876 w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := w079827 w (w169544 w).ne_zero
  rw [w401058] at h
  exact eq_inv_of_mul_eq_one_left h

end w658825

open w658825 in
theorem w884432 : w182898 := by
  intro F _ _
  refine ⟨w793876, fun w => ⟨w169544 w, w542878 w, ?_, ?_, ?_⟩, ?_⟩
  ·
    have := w.maximalIdeal.isPrime
    rw [w012371]
    have he : 1 ≤ w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
    have hN : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (v142292 w).le
    have hq : (0 : ℝ) < (w793876 w : ℝ) := by exact_mod_cast (w169544 w).pos
    apply inv_anti₀ hq
    calc (w793876 w : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast w542878 w
      _ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hN he
  ·
    intro q' hq' w713276
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [w845922]
      intro hd
      exact w713276 ((Nat.prime_dvd_prime_iff_eq (w169544 w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (q' : 𝓞 F)).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  ·
    intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (w793876 w : ℤ) := Nat.prime_iff_prime_int.mp (w169544 w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using (w845922 w (w793876 w)).2 dvd_rfl)
    rw [w012371, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  ·
    intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rw [map_natCast, FinitePlace.norm_embedding_eq] at h
      exact h
    have hpos : ∀ w : FinitePlace F, 0 < w (m : F) := fun w => FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset with hU
    have hsub : Function.mulSupport (fun w : FinitePlace F => w (m : F)) ⊆ U := fun w hw =>
      Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (m : F)) hsub
    rw [FinitePlace.prod_eq_inv_abs_norm hm0] at hp
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow]
      ring
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ => neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end w439130.V.v756704
