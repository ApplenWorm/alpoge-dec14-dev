import Mathlib

open MvPolynomial

namespace w439130.w705092.w151119.w091401

variable {L : Type} [Field L]

private lemma w310208 {F : MvPolynomial (Fin 3) L} {n : ℕ}
    (hF : F.IsHomogeneous n) (t : L) (x : Fin 3 → L) : eval (t • x) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = n := by
    have := hF (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

private lemma w640461 : ringKrullDim (MvPolynomial (Fin 3) L) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private lemma w261972 {I : Ideal (MvPolynomial (Fin 3) L)} (hI : I ≠ ⊤) : I.height ≤ 3 := by
  have := Ideal.height_le_ringKrullDim_of_ne_top hI
  rw [w640461] at this
  exact WithBot.coe_le_coe.mp this

private lemma w734739 {A B : MvPolynomial (Fin 3) L} (w671926 : A ≠ 0) (hAB : IsRelPrime A B)
    {P : Ideal (MvPolynomial (Fin 3) L)} (hP : P ∈ (Ideal.span {A, B}).minimalPrimes) :
    2 ≤ P.height := by
  have hPp : P.IsPrime := hP.1.1
  have w261986 : A ∈ P := hP.1.2 (Ideal.subset_span (by simp))
  have w638418 : B ∈ P := hP.1.2 (Ideal.subset_span (by simp))
  have w417569 : P ≠ ⊥ := fun h => w671926 (by rw [h] at w261986; simpa using w261986)
  have h0 : P.height ≠ 0 := fun h => w417569 (Ideal.height_eq_zero_iff_eq_bot.mp h)
  have h1 : P.height ≠ 1 := by
    intro h1
    obtain ⟨π, w635700, hπ⟩ := hPp.exists_mem_prime_of_ne_bot w417569
    have w788995 := Ideal.eq_span_singleton_of_height_eq_one h1 w635700 hπ
    rw [w788995, Ideal.mem_span_singleton] at w261986 w638418
    exact hπ.not_isUnit (hAB w261986 w638418)
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hk] at hlt h0 h1
  norm_cast at hlt h0 h1
  omega

theorem w100723 [IsAlgClosed L] {m : ℕ}
    {A B l : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    (hl : l.IsHomogeneous 1) (w671926 : A ≠ 0) (hAB : IsRelPrime A B)
    (hP : ∀ P ∈ (Ideal.span {A, B}).minimalPrimes, l ∉ P) (x : Fin 3 → L)
    (hx : eval x l = 0) (hxA : eval x A = 0) (hxB : eval x B = 0) : x = 0 := by
  classical
  by_contra hx0
  set J : Ideal (MvPolynomial (Fin 3) L) := Ideal.span {l, A, B} with w094489
  have w513829 : 3 ≤ J.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q hQ => ?_
    have hQp : Q.IsPrime := hQ.1.1
    have w077823 : Ideal.span {A, B} ≤ Q := by
      refine Ideal.span_le.mpr fun y hy => hQ.1.2 (Ideal.subset_span ?_)
      rcases hy with rfl | rfl <;> simp
    obtain ⟨P, w083501, hPQ⟩ := Ideal.exists_minimalPrimes_le w077823
    have := w083501.1.1
    have w497336 : l ∈ Q := hQ.1.2 (Ideal.subset_span (by simp))
    have hlt : P < Q := lt_of_le_of_ne hPQ fun h => hP P w083501 (h ▸ w497336)
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h2 := w734739 w671926 hAB w083501
    calc (3 : ℕ∞) = 2 + 1 := by norm_num
      _ ≤ P.height + 1 := by gcongr
      _ ≤ Q.height := h3
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let Q : L → Ideal (MvPolynomial (Fin 3) L) := fun s => vanishingIdeal L {s • x}
  have w417636 : ∀ s, J ≤ Q s := by
    intro s
    refine Ideal.span_le.mpr fun y hy => ?_
    rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff]
    change eval (s • x) y = 0
    rcases hy with rfl | rfl | rfl
    · rw [w310208 hl, hx, mul_zero]
    · rw [w310208 hA, hxA, mul_zero]
    · rw [w310208 hB, hxB, mul_zero]
  have w159613 : ∀ s, Q s ∈ J.minimalPrimes := fun s =>
    Ideal.mem_minimalPrimes_of_height_le (w417636 s)
      (le_trans (w261972 Ideal.IsPrime.ne_top') w513829)
  have hinj : Function.Injective Q := by
    intro s s' hss'
    have hmem : X i - C (s * x i) ∈ Q s := by
      rw [mem_vanishingIdeal_singleton_iff]
      change eval (s • x) _ = 0
      simp
    have w455385 : X i - C (s * x i) ∈ Q s' := hss' ▸ hmem
    rw [mem_vanishingIdeal_singleton_iff] at w455385
    change eval (s' • x) _ = 0 at w455385
    simp only [map_sub, eval_X, eval_C, Pi.smul_apply, smul_eq_mul] at w455385
    have : (s' - s) * x i = 0 := by linear_combination w455385
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hi)).symm
  exact Set.infinite_range_of_injective hinj
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset (Set.range_subset_iff.mpr w159613))

end w439130.w705092.w151119.w091401
