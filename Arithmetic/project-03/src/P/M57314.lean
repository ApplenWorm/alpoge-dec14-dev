module
public import P.M36024
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w247410
open NumberField IsDedekindDomain IsLocalRing

public theorem w445403 : w474933 := by
  intro L' K' _ _ _ _ n u w' O w214339 hrank P hP
  classical
  set A := (w'.valuation L').valuationSubring
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w'.valuation L' (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc0 : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  refine ⟨d, hc0, ?_⟩
  have w098429 : ∀ d', w'.valuation L' (P.coeff d') ≤ w'.valuation L' (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  have w986022 : w'.valuation L' (P.coeff d) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  set Q := MvPolynomial.C (P.coeff d)⁻¹ * P with hQ
  have w894379 : ∀ d', Q.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have w153896 : ∀ d', w'.valuation L' (Q.coeff d') ≤ 1 := by
    intro d'
    rw [w894379, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 w986022), mul_one]
    exact w098429 d'
  have w308868 : Q.coeff d = 1 := by rw [w894379, inv_mul_cancel₀ hc0]
  have hPQ : MvPolynomial.aeval u P = algebraMap L' K' (P.coeff d) * MvPolynomial.aeval u Q := by
    rw [hQ, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have hlift : ∃ Q₀ : MvPolynomial (Fin n) A, MvPolynomial.map (algebraMap A L') Q₀ = Q := by
    rw [← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d', -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, w153896 d'⟩, rfl⟩
  obtain ⟨Q₀, w686030⟩ := hlift
  have w418967 : ∀ k : ℕ, MvPolynomial.map (residue A) (Q₀ ^ k) ≠ 0 := by
    intro k
    rw [map_pow]
    refine pow_ne_zero _ fun h => ?_
    have h1 : (MvPolynomial.map (residue A) Q₀).coeff d = 0 := by simp [h]
    rw [MvPolynomial.coeff_map] at h1
    have h2 : Q₀.coeff d = 1 := by
      apply Subtype.val_injective
      have : (MvPolynomial.map (algebraMap A L') Q₀).coeff d = Q.coeff d := by rw [w686030]
      rw [MvPolynomial.coeff_map, w308868] at this
      exact this
    rw [h2, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨q, hq⟩ := w'.valuation_exists_uniformizer L'
  have w094685 : w'.valuation L' q < 1 := by
    rw [hq, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.2 (by norm_num)
  have w190203 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact absurd hq.symm (by simp)
  have w225853 : ∀ k : ℕ, MvPolynomial.aeval u (MvPolynomial.C q⁻¹ * Q ^ k) ∈ O → False := by
    intro k hk
    apply w418967 k
    refine MvPolynomial.ext _ _ fun d' => ?_
    rw [MvPolynomial.coeff_map]
    show residue A ((Q₀ ^ k).coeff d') = 0
    rw [residue_eq_zero_iff, mem_maximalIdeal,
      mem_nonunits_iff]
    rintro ⟨b, hb⟩
    have h1 := (w214339 _).1 hk d'
    rw [MvPolynomial.coeff_C_mul, ← w686030, ← map_pow, MvPolynomial.coeff_map, map_mul, map_inv₀,
      inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w190203)), mul_one] at h1
    have h2 : w'.valuation L' ((b : A) : L') * w'.valuation L' (((b⁻¹ : Aˣ) : A) : L') = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp
    have h3 : w'.valuation L' (((b⁻¹ : Aˣ) : A) : L') ≤ 1 := ((b⁻¹ : Aˣ) : A).2
    rw [hb] at h2
    have h4 : (1 : _) ≤ w'.valuation L' ((Q₀ ^ k).coeff d' : L') := by
      by_contra hlt
      push_neg at hlt
      have := mul_lt_one_of_lt_of_le hlt h3
      rw [h2] at this
      exact lt_irrefl _ this
    exact absurd (h4.trans h1) (not_le.2 w094685)
  set x := MvPolynomial.aeval u Q with hx
  have w538510 : x ∈ O := (w214339 Q).2 w153896
  have hx1 : O.valuation x = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 w538510) ?_
    by_contra hlt
    push_neg at hlt
    rcases eq_or_ne x 0 with h0 | h0
    · apply w225853 1
      rw [map_mul, pow_one, ← hx, h0, mul_zero]
      exact O.zero_mem
    · have w852013 : x⁻¹ ∉ O := by
        rw [← O.valuation_le_one_iff, map_inv₀, not_le]
        exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 h0, hlt⟩
      obtain ⟨k, hk⟩ := hrank q w190203 w094685 x w538510 w852013
      apply w225853 k
      rw [map_mul, map_pow, ← hx, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
  rw [hPQ, map_mul, hx1, mul_one]

end w439130.w611278.w681870.w247410
