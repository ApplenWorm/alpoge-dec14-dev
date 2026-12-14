module
public import P.M85057
public import P.M28130

@[expose] public section

namespace w439130.w611278

open MvPolynomial Cardinal

variable {ι : Type} {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}

private lemma w658859 (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (coord : Fin d → MvPolynomial ι ℂ) (i : ι) (x : ι → ℂ) :
    eval x ((E.map (eval₂Hom C coord)).eval (X i)) =
      w588340 E (fun j => eval x (coord j)) (x i) := by
  have hcomp : (eval x).comp (eval₂Hom C coord) =
      eval (fun j => eval x (coord j)) := by
    ext <;> simp
  rw [w588340, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hcomp, eval_X]

private lemma w757425 [Fintype ι] (hP : P.IsPrime)
    (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (coord : Fin d → MvPolynomial ι ℂ) (i : ι)
    (hE : ∀ x ∈ zeroLocus ℂ P, w588340 E (fun j => eval x (coord j)) (x i) = 0) :
    (E.map (eval₂Hom C coord)).eval (X i) ∈ P := by
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P, mem_vanishingIdeal_iff]
  intro x hx
  change eval x _ = 0
  rw [w658859]
  exact hE x hx

private lemma w784287 (coord : Fin d → MvPolynomial ι ℂ)
    (R : MvPolynomial (Fin d) ℂ) :
    aeval (fun j => Ideal.Quotient.mk P (coord j)) R = Ideal.Quotient.mk P (aeval coord R) :=
  (DFunLike.congr_fun (comp_aeval coord (Ideal.Quotient.mkₐ ℂ P)) R).symm

private lemma w122894 [Fintype ι] (hP : P.IsPrime)
    (coord : Fin d → MvPolynomial ι ℂ) (hint : w045499 P coord) :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j)))
      (MvPolynomial ι ℂ ⧸ P) := by
  set S := Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j))
  let φ : MvPolynomial (Fin d) ℂ →+* S := eval₂Hom (algebraMap ℂ S) fun j =>
    ⟨Ideal.Quotient.mk P (coord j), Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hφ : (algebraMap S (MvPolynomial ι ℂ ⧸ P)).comp φ =
      (Ideal.Quotient.mk P).comp (eval₂Hom C coord) := by
    ext
    · simp [φ]
      rfl
    · simp [φ]
  have hX : ∀ i, IsIntegral S (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, w132949, hE⟩ := hint i
    refine ⟨E.map φ, w132949.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂, ← Polynomial.eval_map,
      Ideal.Quotient.eq_zero_iff_mem]
    exact w757425 hP E coord i hE
  constructor
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : Ideal.Quotient.mk P (C c) = algebraMap S _ (algebraMap ℂ S c) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [hc]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

private theorem w785445 : w994652 := by
  intro ι _ P h d 𝒢 coord hP h𝒢 hint R hR hmem
  have := hP
  have : FaithfulSMul ℂ (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  have hind : AlgebraicIndependent ℂ fun j => Ideal.Quotient.mk P (𝒢.coord j) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro R' hR'
    by_contra w713276
    apply h𝒢.2.2.2.1 R' w713276
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← w784287]
    exact hR'
  have hle : #(Fin d) ≤ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ P) := hind.cardinalMk_le_trdeg
  have := w122894 hP coord hint
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ
    (fun j => Ideal.Quotient.mk P (coord j)) hle
  have w579418 : aeval (fun j => Ideal.Quotient.mk P (coord j)) R = 0 :=
    (w784287 coord R).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  exact hR (hbasis.1 (w579418.trans (map_zero _).symm))

public theorem w507717 : w955140 := by
  intro ι _ P h d 𝒢 hP h𝒢
  filter_upwards [w321772 ι P h d 𝒢 hP h𝒢] with a ha
  have hint := w245404 ι P d a ha
  exact ⟨w785445 ι P h d 𝒢 (w316795 a) hP h𝒢 hint, hint⟩

end w439130.w611278
