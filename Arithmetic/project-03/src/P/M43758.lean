module

public import P.M38560
public import P.M92914

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma w351683 (𝒢 : w969611 ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.v812463 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, w969611.v812463]

private lemma w925837 (𝒢 : w969611 ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = w588340 E (𝒢.v812463 x) (eval x q) := by
  rw [w588340, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.v812463 x) from
      RingHom.ext fun R => w351683 𝒢 x R]

private lemma w182329 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) :
    q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma w277263 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : w969611 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, w588340 E (𝒢.v812463 x) (x i) = 0) (B : MvPolynomial ι ℂ) :
    ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have w062960 : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, w132949, hE⟩ := hint i
    refine ⟨E, w132949, ?_⟩
    rw [← Polynomial.aeval_def, w062960, Ideal.Quotient.eq_zero_iff_mem]
    refine w182329 hP _ fun x hx => ?_
    rw [w925837, eval_X]
    exact hE x hx
  have hB : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P B) := by
    induction B using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk P (C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      exact hp.mul (hX i)
  obtain ⟨E, w132949, hE⟩ := hB
  refine ⟨E, w132949, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← w062960, Polynomial.aeval_def]
  exact hE

private lemma w091989 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : w969611 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, w588340 E (𝒢.v812463 x) (x i) = 0)
    {B : MvPolynomial ι ℂ} (hB : B ∉ P) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) c ≠ 0 → eval x B ≠ 0 := by
  obtain ⟨E, w132949, hE⟩ := w277263 hP 𝒢 hint B
  obtain ⟨q, w214820, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E w132949.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at w214820
  have w681560 : q.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
    rw [w214820, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hE
    exact (hP.mem_or_mem hE).resolve_left fun h => hB (hP.mem_of_pow_mem _ h)
  refine ⟨q.coeff 0, hq, fun x hx hc h0 => hc ?_⟩
  have h : eval x (q.eval₂ (aeval 𝒢.coord).toRingHom B) = 0 := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx _ w681560
  rw [w925837, h0, w588340,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

private def w969611.w788979 (𝒢 : w969611 ι d) (c : MvPolynomial (Fin d) ℂ) :
    w969611 ι d :=
  { 𝒢 with w739387 := 𝒢.w739387 * c, w136368 := fun i => Polynomial.C c * 𝒢.w136368 i }

private lemma w043431 (𝒢 : w969611 ι d) (c : MvPolynomial (Fin d) ℂ)
    (s : Fin d → ℂ) (hs : eval s (𝒢.w788979 c).w739387 ≠ 0) :
    eval s 𝒢.w739387 ≠ 0 ∧ eval s c ≠ 0 := by
  change eval s (𝒢.w739387 * c) ≠ 0 at hs
  rw [map_mul] at hs
  exact mul_ne_zero_iff.mp hs

private lemma w134887 {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ}
    (𝒢 : w969611 ι d) (hG : 𝒢.v381033 P h) {c : MvPolynomial (Fin d) ℂ}
    (hc : c ≠ 0) : (𝒢.w788979 c).v381033 P h := by
  obtain ⟨hm, hirr, hD, hind, hint, hF, hnum, w423081, hsep⟩ := hG
  refine ⟨hm, hirr, mul_ne_zero hD hc, hind, hint, hF, fun x hx hx0 => ?_,
    fun s y hs hy => w423081 s y (w043431 𝒢 c s hs).1 hy,
    fun s hs => hsep s (w043431 𝒢 c s hs).1⟩
  obtain ⟨hhx, w860779⟩ := hnum x hx (w043431 𝒢 c _ hx0).1
  refine ⟨hhx, fun i => ?_⟩
  change eval (𝒢.v812463 x) (𝒢.w739387 * c) * x i =
    w588340 (Polynomial.C c * 𝒢.w136368 i) (𝒢.v812463 x) (eval x 𝒢.sep)
  rw [map_mul, w588340, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
    Polynomial.eval_C, ← w588340, ← w860779 i]
  ring

public theorem w122713 : w280551 := by
  intro ι _ P h d 𝒢 B hP hG hB
  obtain ⟨c, hc, w536415⟩ := w091989 hP 𝒢 hG.2.2.2.2.1 hB
  refine (w766040 ι P h d (𝒢.w788979 c) hP
    (w134887 𝒢 hG hc)).trans (closure_mono ?_)
  rintro x ⟨hx, hx0⟩
  obtain ⟨hD, hcx⟩ := w043431 𝒢 c _ hx0
  exact ⟨hx, hD, w536415 x hx hcx⟩

end w439130.w611278
