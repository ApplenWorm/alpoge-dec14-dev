module
public import P.M09499
public import P.M45443

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716.w039529.w406793
open NumberField IsDedekindDomain

theorem w138365 : w549030 := by
  intro L K _ _ _ _ n u w O hG _ hrank P hP
  classical
  have hsupp : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w.valuation L (P.coeff d)) hsupp
  have hcd : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hle : ∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  refine ⟨d, hcd, hle, ?_⟩
  set P' := MvPolynomial.C (P.coeff d)⁻¹ * P with hP'
  have w189507 : ∀ d', P'.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have w961853 : 0 < w.valuation L (P.coeff d) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcd)
  have w216837 : ∀ d', w.valuation L (P'.coeff d') ≤ 1 := by
    intro d'
    rw [w189507, map_mul, map_inv₀, inv_mul_le_iff₀ w961853, mul_one]
    exact hle d'
  have w949116 : P'.coeff d = 1 := by rw [w189507, inv_mul_cancel₀ hcd]
  have hx : MvPolynomial.aeval u P' ∈ O := (hG P').2 w216837
  obtain ⟨l, hl, w815067⟩ := w150362.w989013 w
  have w190203 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have w008990 : 0 < w.valuation L (l : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w190203)
  have hunit : O.valuation (MvPolynomial.aeval u P') = 1 := by
    by_contra w713276
    have hlt : O.valuation (MvPolynomial.aeval u P') < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hx) w713276
    obtain ⟨k, hk⟩ : ∃ k : ℕ, MvPolynomial.aeval u P' ^ k * (algebraMap L K (l : L))⁻¹ ∈ O := by
      by_cases hx0 : MvPolynomial.aeval u P' = 0
      · exact ⟨1, by rw [hx0, pow_one, zero_mul]; exact O.zero_mem⟩
      · refine hrank (l : L) w190203 w815067 _ hx fun hinv => ?_
        have h2 := (O.valuation_le_one_iff _).2 hinv
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at h2
        exact absurd hlt (not_lt.2 h2)
    have w724196 : MvPolynomial.aeval u (MvPolynomial.C (l : L)⁻¹ * P' ^ k) ∈ O := by
      rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
    have w740289 : ∀ d', w.valuation L ((P' ^ k).coeff d') < 1 := by
      intro d'
      have h := (hG _).1 w724196 d'
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ w008990, mul_one] at h
      exact lt_of_le_of_lt h w815067
    set A := (w.valuation L).valuationSubring with hA
    have w207513 : ∀ d', P'.coeff d' ∈ A := fun d' => (Valuation.mem_valuationSubring_iff _ _).2 (w216837 d')
    let w863079 : MvPolynomial (Fin n) A :=
      ∑ d' ∈ P'.support, MvPolynomial.monomial d' ⟨P'.coeff d', w207513 d'⟩
    have w161318 : ∀ d', ((w863079.coeff d' : A) : L) = P'.coeff d' := by
      intro d'
      simp only [w863079, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h]
        rfl
    have w428092 : MvPolynomial.map A.subtype w863079 = P' :=
      MvPolynomial.ext _ _ fun d' => by rw [MvPolynomial.coeff_map]; exact w161318 d'
    have w069850 : ∀ x : L, w.valuation L x < 1 ↔ A.valuation x < 1 := fun x => by
      rw [← not_le, ← not_le]
      exact not_congr (by simpa only [map_one] using
        Valuation.isEquiv_valuation_valuationSubring (w.valuation L) 1 x)
    have hres : MvPolynomial.map (IsLocalRing.residue A) (w863079 ^ k) = 0 := by
      refine MvPolynomial.ext _ _ fun d' => ?_
      rw [MvPolynomial.coeff_map]
      change IsLocalRing.residue A ((w863079 ^ k).coeff d') = 0
      rw [IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← w069850]
      have h := w740289 d'
      rwa [← w428092, ← map_pow, MvPolynomial.coeff_map] at h
    have w183632 : MvPolynomial.map (IsLocalRing.residue A) w863079 ≠ 0 := by
      intro h
      have h1 := congrArg (fun p => p.coeff d) h
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h1
      have h2 : w863079.coeff d = 1 := Subtype.ext (by rw [w161318, w949116]; rfl)
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    exact w183632 (IsReduced.eq_zero _ ⟨k, (map_pow _ _ _).symm.trans hres⟩)
  have w788995 : P = MvPolynomial.C (P.coeff d) * P' := by
    rw [hP', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcd, map_one, one_mul]
  conv_lhs => rw [w788995]
  rw [map_mul, MvPolynomial.aeval_C, map_mul, hunit, mul_one]

end w439130.w611278.w681870.w217716.w039529.w406793
