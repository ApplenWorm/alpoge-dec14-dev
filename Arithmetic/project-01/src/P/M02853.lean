module
public import P.M94614
public import P.M40813

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w046419
open NumberField IsDedekindDomain
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ}

def v746314 (c : L) : MvPolynomial (Fin g) L →ₐ[L] MvPolynomial (Fin g) L :=
  MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i

theorem w977063 (c : L) (α : Fin g →₀ ℕ) (a : L) :
    v746314 c (MvPolynomial.monomial α a) = MvPolynomial.monomial α (c ^ α.degree * a) := by
  rw [v746314, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.degree_eq_sum]
  simp only [mul_pow, Finsupp.prod_mul, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_pow α fun _ => MvPolynomial.C c, Finset.prod_pow_eq_pow_sum, map_mul, map_pow]
  ring

theorem w732679 {c : L} (hc : c ≠ 0) : Function.Injective (v746314 (g := g) c) := by
  have h : (v746314 c⁻¹).comp (v746314 c) = AlgHom.id L (MvPolynomial (Fin g) L) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [v746314, ← mul_assoc, ← MvPolynomial.C_mul, hc]
  exact Function.LeftInverse.injective (g := v746314 c⁻¹) fun P => by simpa using AlgHom.congr_fun h P

theorem w836656 (v : Valuation L ℤᵐ⁰) (P : MvPolynomial (Fin g) L) :
    ∃ a, w805693 v (P : MvPowerSeries (Fin g) L) a := by
  classical
  obtain ⟨α, -, hα⟩ := Finset.exists_max_image (insert 0 P.support) (fun β => v (P.coeff β))
    ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨v (P.coeff α), fun β => ?_, α, by rw [MvPolynomial.coeff_coe]⟩
  rw [MvPolynomial.coeff_coe]
  by_cases hβ : β ∈ P.support
  · exact hα β (Finset.mem_insert_of_mem hβ)
  · have : P.coeff β = 0 := by simpa [MvPolynomial.mem_support_iff] using hβ
    rw [this, map_zero]
    exact zero_le'

theorem w004611 (v : Valuation L ℤᵐ⁰) {π c : L} (hπ : v π < 1) (hc : c ≠ 0)
    (P : MvPolynomial (Fin g) L) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ Q : MvPolynomial (Fin g) v.integer,
      v746314 c (Q.map v.integer.subtype) = MvPolynomial.C (π ^ k) * P := by
  classical
  have key : ∀ α, ∃ n : ℕ, ∀ k ≥ n, v (π ^ k * (P.coeff α / c ^ α.degree)) ≤ 1 := by
    intro α
    by_cases h0 : P.coeff α / c ^ α.degree = 0
    · exact ⟨0, fun k _ => by simp [h0]⟩
    · have w713276 : v (P.coeff α / c ^ α.degree) ≠ 0 := (Valuation.ne_zero_iff v).2 h0
      obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ (Units.mk0 _ w713276)⁻¹
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0] at hn
      refine ⟨n, fun k hk => ?_⟩
      rw [map_mul, map_pow]
      calc v π ^ k * v (P.coeff α / c ^ α.degree) ≤ v π ^ n * v (P.coeff α / c ^ α.degree) :=
            mul_le_mul' (pow_le_pow_right_of_le_one' hπ.le hk) le_rfl
        _ ≤ (v (P.coeff α / c ^ α.degree))⁻¹ * v (P.coeff α / c ^ α.degree) :=
            mul_le_mul' hn.le le_rfl
        _ = 1 := inv_mul_cancel₀ w713276
  choose n hn using key
  refine ⟨∑ α ∈ P.support, n α, fun k hk => ?_⟩
  have hint : ∀ α, v (π ^ k * (P.coeff α / c ^ α.degree)) ≤ 1 := fun α => by
    by_cases hα : α ∈ P.support
    · exact hn α k ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα).trans hk)
    · have : P.coeff α = 0 := by simpa [MvPolynomial.mem_support_iff] using hα
      simp [this]
  refine ⟨∑ α ∈ P.support, MvPolynomial.monomial α ⟨_, hint α⟩, ?_⟩
  rw [map_sum, map_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.map_monomial, w977063, MvPolynomial.C_mul_monomial]
  congr 1
  simp only [Subring.subtype_apply]
  field_simp

variable {K : Type} [Field K] [Algebra L K]

def w978319 (R : Subring K) (v : Valuation L ℤᵐ⁰) (hR : ∀ c : L, v c ≤ 1 → algebraMap L K c ∈ R) :
    v.integer →+* R :=
  ((algebraMap L K).comp v.integer.subtype).codRestrict R fun c => hR c c.2

variable (R : Subring K) (v : Valuation L ℤᵐ⁰) (hR : ∀ c : L, v c ≤ 1 → algebraMap L K c ∈ R) (U : Fin g → R)

theorem w516695 (τ : R →+* MvPowerSeries (Fin g) L)
    (w533035 : ∀ (a : L) (h : algebraMap L K a ∈ R), v a ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C a) (c : L)
    (w619907 : ∀ i, τ (U i) = MvPowerSeries.C c * MvPowerSeries.X i) (Q : MvPolynomial (Fin g) v.integer) :
    τ (MvPolynomial.eval₂Hom (w978319 R v hR) U Q) =
      (v746314 c (Q.map v.integer.subtype) : MvPowerSeries (Fin g) L) := by
  have h : τ.comp (MvPolynomial.eval₂Hom (w978319 R v hR) U) = MvPolynomial.coeToMvPowerSeries.ringHom.comp
      ((v746314 c).toRingHom.comp (MvPolynomial.map v.integer.subtype)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have : w978319 R v hR a = ⟨algebraMap L K a, hR a a.2⟩ := rfl
      simp [this, w533035 _ _ a.2, v746314]
    · intro i
      simp [v746314, w619907]
  exact RingHom.congr_fun h Q

theorem coe_eval₂Hom (c : L) (T : Fin g → K) (hT : ∀ i, (U i : K) = algebraMap L K c * T i)
    (Q : MvPolynomial (Fin g) v.integer) :
    (MvPolynomial.eval₂Hom (w978319 R v hR) U Q : K) =
      MvPolynomial.aeval T (v746314 c (Q.map v.integer.subtype)) := by
  have h : R.subtype.comp (MvPolynomial.eval₂Hom (w978319 R v hR) U) = (MvPolynomial.aeval T).toRingHom.comp
      ((v746314 c).toRingHom.comp (MvPolynomial.map v.integer.subtype)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w978319, v746314]
      rfl
    · intro i
      simp [v746314, hT]
  exact RingHom.congr_fun h Q

end w439130.w611278.w681870.w046419
