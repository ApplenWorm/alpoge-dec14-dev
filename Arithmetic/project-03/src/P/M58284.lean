module
public import P.M38405
public import P.M98676

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open scoped NNReal
open w439130.w611278.w681870.w046419

namespace w599392

variable {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0)

def w290733 (P : MvPolynomial (Fin g) E) : ℝ≥0 := P.support.sup fun d => u (P.coeff d)

theorem w201504 (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ w290733 u P := by
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem w854524 (P : MvPolynomial (Fin g) E) :
    w805693 u (P : MvPowerSeries (Fin g) E) (w290733 u P) := by
  refine ⟨fun β => by rw [MvPolynomial.coeff_coe]; exact w201504 u P β, ?_⟩
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup P.support hP fun d => u (P.coeff d)
    exact ⟨d, by rw [MvPolynomial.coeff_coe]; exact hd.symm⟩
  · have h0 : P = 0 := MvPolynomial.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hP)
    subst h0
    exact ⟨0, by simp [w290733]⟩

theorem w212146 {G : MvPowerSeries (Fin g) E} {a b : ℝ≥0} (ha : w805693 u G a)
    (hb : w805693 u G b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  refine le_antisymm ?_ ?_
  · rw [← hα]
    exact hb.1 α
  · rw [← hβ]
    exact ha.1 β

theorem w728664 (P Q : MvPolynomial (Fin g) E) : w290733 u (P * Q) = w290733 u P * w290733 u Q := by
  have h1 := w854524 u (P * Q)
  rw [MvPolynomial.coe_mul] at h1
  exact w212146 u h1 (w734954 E ℝ≥0 g u _ _ _ _ (w854524 u P) (w854524 u Q))

theorem w848797 (P Q : MvPolynomial (Fin g) E) : w290733 u (P + Q) ≤ max (w290733 u P) (w290733 u Q) :=
  Finset.sup_le fun d _ => by
    rw [MvPolynomial.coeff_add]
    exact (u.map_add _ _).trans (max_le_max (w201504 u P d) (w201504 u Q d))

theorem w664277 {P : MvPolynomial (Fin g) E} (h : w290733 u P = 0) : P = 0 :=
  MvPolynomial.ext _ _ fun d => by
    rw [MvPolynomial.coeff_zero]
    have hd := w201504 u P d
    rw [h] at hd
    exact u.zero_iff.1 (nonpos_iff_eq_zero.1 hd)

def w295431 : Valuation (MvPolynomial (Fin g) E) ℝ≥0 where
  toFun := w290733 u
  map_zero' := by simp [w290733]
  map_one' := by
    classical
    rw [w290733, ← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.sup_singleton, MvPolynomial.coeff_monomial, if_pos rfl, map_one]
  map_mul' := w728664 u
  map_add_le_max' := w848797 u

end w599392

open w599392 in
public theorem w132609 : w246810 := by
  intro E F _ _ _ g T u hT hadj
  let v₀ : Valuation (MvPolynomial (Fin g) E) ℝ≥0 := w295431 u
  have hS : nonZeroDivisors (MvPolynomial (Fin g) E) ≤ v₀.supp.primeCompl := fun x hx => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
    exact fun h0 => nonZeroDivisors.ne_zero hx (w664277 u h0)
  let v₁ := v₀.extendToLocalization hS (FractionRing (MvPolynomial (Fin g) E))
  let φ : F ≃ₐ[E] FractionRing (MvPolynomial (Fin g) E) :=
    (hT.aevalEquivField.trans ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)).symm
  refine ⟨v₁.comap (φ : F →+* FractionRing (MvPolynomial (Fin g) E)), fun P => ?_⟩
  have hφ : φ (MvPolynomial.aeval T P) = algebraMap _ _ P := by
    apply φ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    simp [φ, hT.aevalEquivField_algebraMap_apply_coe]
  show v₁ (φ (MvPolynomial.aeval T P)) = _
  rw [hφ, Valuation.extendToLocalization_apply_map_apply]
  rfl

end w439130.w611278.Dual
