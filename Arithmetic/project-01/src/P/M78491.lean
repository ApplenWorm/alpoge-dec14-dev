import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace w675311.w570399
variable {N : ℕ} {E : Type} [Field E] {I S : Ideal (MvPolynomial (Fin N) E)}

theorem w865349 (hS : ∀ f ∈ S, ∀ l, ∃ e : ℕ, X l ^ e * f ∈ I) (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) :
    ∃ e : ℕ, ∀ k ≥ e, ∀ f ∈ S, f.IsHomogeneous k → f ∈ I := by
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian S : S.FG)
  have h1 : ∀ t : MvPolynomial (Fin N) E, ∃ e : ℕ, t ∈ S → ∀ k ≥ e, ∀ q, homogeneousComponent k (q * t) ∈ I := fun t => by
    by_cases ht : t ∈ S
    swap
    · exact ⟨0, fun h => absurd h ht⟩
    choose u hu using hS t ht
    refine ⟨∑ l, u l + t.totalDegree + 1, fun _ k hk q => ?_⟩
    induction q using MvPolynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add]; exact I.add_mem hp hq
    | monomial α c =>
      by_cases h : ∃ l, u l ≤ α l
      · obtain ⟨l, hl⟩ := h
        refine hI _ ?_ k
        have : monomial α c = monomial (α - Finsupp.single l (u l)) c * X l ^ u l := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hl)]
        rw [this, mul_assoc]
        exact I.mul_mem_left _ (hu l)
      · push Not at h
        have a := totalDegree_mul (monomial α c) t
        have b := totalDegree_monomial_le α c
        have c' : (α.sum fun _ => id) ≤ ∑ l, u l := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          exact Finset.sum_le_sum fun l _ => (h l).le
        rw [homogeneousComponent_eq_zero _ _ (by omega)]
        exact I.zero_mem
  choose e he using h1
  refine ⟨T.sup e, fun k hk f hs hf => ?_⟩
  have : ∀ g ∈ Ideal.span (T : Set (MvPolynomial (Fin N) E)), ∀ q, homogeneousComponent k (q * g) ∈ I := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem t ht => exact he t (hT ▸ Ideal.subset_span ht) k ((Finset.le_sup ht).trans hk)
    | zero => simp
    | add a b _ _ ha hb => intro q; rw [mul_add, map_add]; exact I.add_mem (ha q) (hb q)
    | smul a x _ h => intro q; rw [smul_eq_mul, ← mul_assoc]; exact h _
  simpa [homogeneousComponent_eq_self hf] using this f (hT.ge hs) 1

theorem v489398 [CharZero E] (hS : ∀ f, (∀ l, X l * f ∈ S) → f ∈ S) :
    ∃ l : Fin N → ℤ, ∀ f, (∑ i, C (l i : E) * X i) * f ∈ S → f ∈ S := by
  classical
  let R := MvPolynomial (Fin N) E
  have fin : Finite (associatedPrimes R (R ⧸ S)) := associatedPrimes.finite R (R ⧸ S)
  let V : associatedPrimes R (R ⧸ S) → Submodule ℚ (Fin N → ℚ) := fun P =>
    { carrier := {l | (∑ i, C (l i : E) * X i : R) ∈ P.1}
      add_mem' := fun {a b} ha hb => by
        have := P.1.add_mem ha hb
        simpa [add_mul, Finset.sum_add_distrib] using this
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        have := P.1.mul_mem_left (C (c : E)) ha
        rw [Finset.mul_sum] at this
        simpa [mul_assoc] using this }
  have hV : ∀ P, V P ≠ ⊤ := fun P h => by
    obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.1 P.2
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf : f ∈ S := hS f fun l => by
      have h1 : (∑ i, C (((Pi.single l 1 : Fin N → ℚ) i : ℚ) : E) * X i : R) ∈ P.1 := (h ▸ Submodule.mem_top : Pi.single l 1 ∈ V P)
      rw [Finset.sum_eq_single l (fun i _ hi => by simp [hi]) (by simp), hx, Submodule.mem_colon_singleton] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [Algebra.smul_def] using h1)
    refine hp.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [hx, Submodule.mem_colon_singleton, Ideal.Quotient.eq_zero_iff_mem.2 hf]
    simp
  obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) l
  choose z hz using hb
  refine ⟨z, fun f hf => by_contra fun h => ?_⟩
  obtain ⟨P, hP, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (Ideal.Quotient.mk S f) (mt Ideal.Quotient.eq_zero_iff_mem.1 h)
  have w055743 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine hl ⟨P, hP⟩ (((V ⟨P, hP⟩).smul_mem_iff w055743).1 ?_)
  have e : ((b : ℤ) : ℚ) • l = fun i => (z i : ℚ) := funext fun i => by simpa using (hz i).symm
  rw [e]
  refine le (Submodule.mem_colon_singleton.2 ?_)
  have := Ideal.Quotient.eq_zero_iff_mem.2 hf
  simpa [Algebra.smul_def, R] using this
end w675311.w570399
