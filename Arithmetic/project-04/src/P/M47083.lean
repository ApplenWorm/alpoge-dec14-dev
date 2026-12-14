import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M44476
import P.M68368
import P.M74505

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.G.w423566

open w733392 w733392.G NumberField IsDedekindDomain IntermediateField

theorem w732675 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le

theorem w802175 : G.w490844 := by
  intro F _ _ t h0 h1
  classical
  have w860464 : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have w987613 : ∀ x : F, x ≠ 0 → {w : HeightOneSpectrum (𝓞 F) | w.valuation F x ≠ 1}.Finite := by
    intro x hx
    have h2 : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
    refine (h2.image FinitePlace.maximalIdeal).subset ?_
    intro w hw
    refine ⟨FinitePlace.mk w, ?_, FinitePlace.maximalIdeal_mk w⟩
    simp only [Function.mem_mulSupport, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    intro h
    exact hw ((w742485 w x).1 h)
  have hfin : {w : HeightOneSpectrum (𝓞 F) | w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1}.Finite :=
    (w987613 t h0).union (w987613 _ w860464)
  have hS : ∀ w, w ∈ hfin.toFinset ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1) := fun w => by simp
  have w062432 : w351889 F t = ∏ w ∈ hfin.toFinset, (Ideal.absNorm w.asIdeal : ℝ) := by
    unfold w351889
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
    · apply Finset.prod_congr rfl
      intro w hw
      rw [if_pos ((hS w).1 hw)]
    · intro w hw
      by_contra hn
      apply (Function.mem_mulSupport.1 hw)
      rw [if_neg (fun h => hn (Finset.mem_coe.2 ((hS w).2 h)))]
  have w463900 : Real.log (w351889 F t) = ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [w062432, Real.log_prod]
    intro w _
    have := w732675 w
    linarith
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  refine ⟨?_, hfin.toFinset, hS, ?_⟩
  · unfold w475315
    rw [w463900]
    exact div_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg (w732675 w)) hd.le
  · unfold w475315
    rw [w463900]

theorem w408448 : G.w305123 := by
  intro F _ _ m hm S hS
  classical
  have hdvd : ∏ w ∈ S, w.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    have := Finset.prod_primes_dvd (s := S.image (fun w => w.asIdeal)) (Ideal.span {(m : 𝓞 F)})
      (by
        intro a ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
        exact w.prime)
      (by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        exact Ideal.dvd_span_singleton.2 (hS w hw))
    rwa [Finset.prod_image (fun a _ b _ h => HeightOneSpectrum.ext h)] at this
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h2
  have h3 : ∏ w ∈ S, Ideal.absNorm w.asIdeal ≤ m ^ Module.finrank ℚ F := Nat.le_of_dvd (by positivity) h2
  have h4 : ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ≤ (m : ℝ) ^ Module.finrank ℚ F := by exact_mod_cast h3
  have h5 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.prod_pos fun w _ => lt_of_lt_of_le one_pos (w732675 w)
  calc ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) = Real.log (∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ)) := by
        rw [Real.log_prod]
        intro w _
        have := w732675 w
        linarith
    _ ≤ Real.log ((m : ℝ) ^ Module.finrank ℚ F) := Real.log_le_log h5 h4
    _ = (Module.finrank ℚ F : ℝ) * Real.log m := by rw [Real.log_pow]


theorem w986631 : G.w655447 := by
  intro E F _ _ _ _ φ w w579066 c hc hφ y q T ⟨hy, hq, ht, hT⟩
  have hc0 : c ≠ 0 := hc.ne'
  have w389279 : ∀ x : E, Core.w034681 w (φ x) ≤ 1 → Core.w034681 w579066 x ≤ 1 := by
    intro x hx
    rw [hφ] at hx
    exact (pow_le_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 hx
  refine ⟨fun i => (w881498 _ _).1 (w389279 _ ((w881498 _ _).2 (hy i))),
    fun i => (w881498 _ _).1 (w389279 _ ((w881498 _ _).2 (hq i))), ?_, ?_⟩
  · have : Core.w034681 w (φ (q 0 - y 0)) < 1 := by simpa using ht
    rw [hφ] at this
    exact (pow_lt_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 this
  · intro i hi
    have h := hT i hi
    have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
        φ (MvPolynomial.aeval y P) := by
      intro P
      have := MvPolynomial.map_aeval (R := ℤ) y φ P
      rw [this, MvPolynomial.aeval_def]
      congr 1
      exact Subsingleton.elim _ _
    have e2 : ((T.factorial : F) * (φ (q i) - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval (fun i => φ (y i)) ((D ℤ)^[j] (MvPolynomial.X i)) * (φ (q 0) - φ (y 0)) ^ j / (j.factorial : F))) =
        φ ((T.factorial : E) * (q i - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) * (q 0 - y 0) ^ j / (j.factorial : E))) := by
      simp only [e1, map_mul, map_sub, map_sum, map_div₀, map_pow, map_natCast]
    rw [e2, ← map_sub, hφ, hφ, ← pow_mul, mul_comm c T, pow_mul] at h
    exact (pow_le_pow_iff_left₀ (AbsoluteValue.nonneg _ _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc0).1 h

theorem w249422 : G.w537776 := by
  intro E F _ _ _ _ φ y M
  have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℤ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  have e2 : ∀ P : MvPolynomial (Fin 5) ℚ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℚ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  constructor
  · unfold w767388
    rw [e1, e1, map_eq_zero, map_ne_zero]
  · unfold Core.w426908
    simp only [e2, map_eq_zero]



end w733392.G.w423566

namespace w733392.G

theorem w621521 : w490844 := w423566.w802175

theorem w420123 : w305123 := w423566.w408448

theorem w374378 : w655447 := w423566.w986631

theorem w888220 : w537776 := w423566.w249422

end w733392.G
