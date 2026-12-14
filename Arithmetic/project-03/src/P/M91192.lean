module
public import P.M02036
import P.M33390

noncomputable section
namespace w439130.w611278.w561494.w905897
open Dual IsLocalRing Polynomial
open scoped NNReal

namespace w814393

variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

theorem w479805 (y : w.valuationSubring) : w915798 w (y : Φ) = residue w.valuationSubring y := by
  unfold w915798
  rw [dif_pos ((Valuation.mem_valuationSubring_iff w _).1 y.2)]

theorem v176407 (y : w.valuationSubring) : IsUnit y ↔ w y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : w ((u : w.valuationSubring) : Φ) * w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Φ) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, map_one]
    refine le_antisymm ((Valuation.mem_valuationSubring_iff w _).1 (u : w.valuationSubring).2) ?_
    calc (1 : ℝ≥0) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff w _).1 (↑u⁻¹ : w.valuationSubring).2)
  · intro h
    have hy0 : (y : Φ) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(y : Φ)⁻¹, (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hy0)⟩

theorem w279128 (y : w.valuationSubring) : residue w.valuationSubring y = 0 ↔ w y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, v176407]
  exact ⟨fun h => lt_of_le_of_ne ((Valuation.mem_valuationSubring_iff w _).1 y.2) h, ne_of_lt⟩

def w956266 (k : Subfield (ResidueField w.valuationSubring)) : Subring Φ :=
  (k.toSubring.comap (residue w.valuationSubring)).map w.valuationSubring.subtype

variable {w}

theorem w783713 {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} :
    x ∈ w956266 w k ↔ ∃ _ : w x ≤ 1, w915798 w x ∈ k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Valuation.mem_valuationSubring_iff w _).1 y.2, ?_⟩
    show w915798 w (y : Φ) ∈ k
    rw [w479805]
    exact hy
  · rintro ⟨h, hk⟩
    refine ⟨⟨x, (Valuation.mem_valuationSubring_iff w _).2 h⟩, ?_, rfl⟩
    show residue w.valuationSubring ⟨x, _⟩ ∈ k
    rw [← w479805]
    exact hk

theorem v400669 {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} (hx : x ∈ w956266 w k)
    (h : w x = 1) : x⁻¹ ∈ w956266 w k := by
  obtain ⟨y, hy, rfl⟩ := hx
  change w (y : Φ) = 1 at h
  have hy0 : (y : Φ) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have h1 : (y : Φ)⁻¹ ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])
  refine ⟨⟨_, h1⟩, ?_, rfl⟩
  have e : residue w.valuationSubring ⟨_, h1⟩ = (residue w.valuationSubring y)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one (residue w.valuationSubring)]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hy0)
  show residue w.valuationSubring ⟨_, h1⟩ ∈ k
  rw [e]
  exact k.inv_mem hy

end w814393

open w814393 in
public theorem w734290 : w814393 := by
  intro F Φ _ _ _ _ c s w g T hT f hf
  haveI : CharZero Φ := charZero_of_injective_algebraMap (algebraMap w687479 Φ).injective
  set k := Subfield.closure (Set.range (w915798 w ∘ c ∘ T))
  have w573381 : ∀ x : w687479, w (algebraMap w687479 Φ x) = s.v x := fun x => by
    rw [← c.commutes]; exact hT.place.const x
  have hint : ∀ n : ℤ, w (n : Φ) = s.v (n : w687479) := fun n => by rw [← w573381, map_intCast (algebraMap w687479 Φ) n]
  have w083233 : ∀ n : ℕ, w (n : Φ) = s.v (n : w687479) := fun n => by rw [← w573381, map_natCast (algebraMap w687479 Φ) n]
  have w290733 : ∀ Y : MvPolynomial (Fin g) ℤ,
      w (c (MvPolynomial.aeval T Y)) = Y.support.sup fun d => s.v (Y.coeff d : w687479) := by
    intro Y
    have h := hT.w290733 (Y.map (algebraMap ℤ w687479))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.support_map_of_injective _ (algebraMap ℤ w687479).injective_int] at h
    refine h.trans ?_
    congr 1
  have w630199 : ∀ i, c (T i) ∈ w956266 w k := fun i =>
    w783713.2 ⟨hT.frame.mem i, Subfield.subset_closure ⟨i, rfl⟩⟩
  have hq : ∀ m n : ℤ, n ≠ 0 → s.v (m : w687479) ≤ s.v (n : w687479) → (m : Φ) * (n : Φ)⁻¹ ∈ w956266 w k := by
    intro m n hn hmn
    set r : ℚ := m / n with hr
    have w865778 : s.v (n : w687479) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hn)
    have hr1 : s.v (r : w687479) ≤ 1 := by
      rw [hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, map_div₀]
      exact (div_le_one (pos_iff_ne_zero.2 w865778)).2 hmn
    have hden : s.v ((r.den : ℕ) : w687479) = 1 := by
      by_cases hp : s.p ∣ r.den
      · exfalso
        have hnum : ¬ s.p ∣ r.num.natAbs := fun h => Nat.not_coprime_of_dvd_of_dvd s.prime.one_lt h hp r.reduced
        have v1 : s.v (r.num : w687479) = 1 := by
          rcases Int.natAbs_eq r.num with h | h
          · conv_lhs => rw [h]
            rw [Int.cast_natCast]
            exact w366615.w779748 s hnum
          · conv_lhs => rw [h]
            rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact w366615.w779748 s hnum
        have v2 : s.v ((r.den : ℕ) : w687479) < 1 := by
          obtain ⟨k', hk'⟩ := hp
          rw [hk', Nat.cast_mul, map_mul]
          exact (mul_le_of_le_one_right' (w366615.w805026 s k')).trans_lt s.lt
        have v3 : s.v ((r.den : ℕ) : w687479) ≠ 0 :=
          (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz)
        rw [Rat.cast_def, map_div₀, v1] at hr1
        exact not_lt.2 ((div_le_one (pos_iff_ne_zero.2 v3)).1 hr1) v2
      · exact w366615.w779748 s hp
    have e : (m : Φ) * (n : Φ)⁻¹ = (r.num : Φ) * ((r.den : ℕ) : Φ)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Rat.cast_def, hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    rw [e]
    exact mul_mem (intCast_mem _ _) (v400669 (natCast_mem _ _) (by rw [w083233, hden]))
  have hM : ∀ (Y : MvPolynomial (Fin g) ℤ) (n₀ : ℤ), n₀ ≠ 0 → (∀ d, s.v (Y.coeff d : w687479) ≤ s.v (n₀ : w687479)) →
      c (MvPolynomial.aeval T Y) * (n₀ : Φ)⁻¹ ∈ w956266 w k := by
    intro Y n₀ hn hY
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
    refine Subring.sum_mem _ fun d _ => ?_
    have e : c (algebraMap ℤ F (Y.coeff d) * ∏ i, T i ^ d i) * (n₀ : Φ)⁻¹ =
        ((Y.coeff d : Φ) * (n₀ : Φ)⁻¹) * ∏ i, c (T i) ^ d i := by
      simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
      ring
    rw [e]
    exact mul_mem (hq _ _ hn (hY d)) (prod_mem fun i _ => pow_mem (w630199 i) _)
  have w724196 : ∀ y ∈ Subring.closure (Set.range T), ∃ Y : MvPolynomial (Fin g) ℤ, MvPolynomial.aeval T Y = y := by
    intro y hy
    have h : y ∈ Algebra.adjoin ℤ (Set.range T) := by
      rw [Algebra.adjoin_int]; exact hy
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact (AlgHom.mem_range _).1 h
  have hK : ∀ κ ∈ Subfield.closure (Set.range T), w (c κ) ≤ 1 → c κ ∈ w956266 w k := by
    intro κ hκ w169478
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hκ
    rcases eq_or_ne z 0 with rfl | w333658
    · rw [div_zero, map_zero]; exact zero_mem _
    obtain ⟨Y, rfl⟩ := w724196 y hy
    obtain ⟨Z, rfl⟩ := w724196 z hz
    have w019127 : Z ≠ 0 := by rintro rfl; exact w333658 (map_zero _)
    obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Z.support (fun d => s.v (Z.coeff d : w687479))
      (MvPolynomial.support_nonempty.2 w019127)
    have w143865 : Z.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
    have w865778 : s.v (Z.coeff d₀ : w687479) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 w143865)
    have wz : w (c (MvPolynomial.aeval T Z)) = s.v (Z.coeff d₀ : w687479) := by
      rw [w290733]
      exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun d => s.v (Z.coeff d : w687479)) hd₀)
    have w961203 : w (c (MvPolynomial.aeval T Y)) ≤ s.v (Z.coeff d₀ : w687479) := by
      rw [map_div₀, map_div₀, wz] at w169478
      exact (div_le_one (pos_iff_ne_zero.2 w865778)).1 w169478
    have w948063 : ∀ d, s.v (Y.coeff d : w687479) ≤ s.v (Z.coeff d₀ : w687479) := by
      intro d
      by_cases hd : d ∈ Y.support
      · exact (Finset.le_sup (f := fun d => s.v (Y.coeff d : w687479)) hd).trans ((w290733 Y).symm.le.trans w961203)
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have w675658 : ∀ d, s.v (Z.coeff d : w687479) ≤ s.v (Z.coeff d₀ : w687479) := by
      intro d
      by_cases hd : d ∈ Z.support
      · exact hmax d hd
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have w160907 : (Z.coeff d₀ : Φ) ≠ 0 := fun h => w865778 (by rw [← hint, h, map_zero])
    have hcz : c (MvPolynomial.aeval T Z) ≠ 0 := by
      intro h; rw [h, map_zero] at wz; exact w865778 wz.symm
    have hu : w (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹) = 1 := by
      rw [map_mul, map_inv₀, wz, hint, mul_inv_cancel₀ w865778]
    have e : c (MvPolynomial.aeval T Y / MvPolynomial.aeval T Z) = (c (MvPolynomial.aeval T Y) * (Z.coeff d₀ : Φ)⁻¹) *
        (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact mul_mem (hM Y _ w143865 w948063) (v400669 (hM Z _ w143865 w675658) hu)
  obtain ⟨q, hqc, w190203, w094685⟩ := hT.w346957 f hf
  have hcf : c f ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 hf
  set t : w.valuationSubring := ⟨c f, hcf⟩
  obtain ⟨w199858, w966650⟩ : q.map (c : F →+* Φ) ∈ Polynomial.lifts w.valuationSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact ⟨⟨c (q.coeff i), (Valuation.mem_valuationSubring_iff w _).2 (hqc i).2⟩, rfl⟩
  have w634340 : w199858.map w.valuationSubring.subtype = q.map (c : F →+* Φ) := w966650
  have e0 : ((w199858.eval t : w.valuationSubring) : Φ) = c (q.eval f) := by
    show w.valuationSubring.subtype (w199858.eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, w634340]
    change Polynomial.eval ((c : F →+* Φ) f) (q.map (c : F →+* Φ)) = (c : F →+* Φ) (q.eval f)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have e1 : (((derivative w199858).eval t : w.valuationSubring) : Φ) = c (q.derivative.eval f) := by
    show w.valuationSubring.subtype ((derivative w199858).eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, w634340]
    change Polynomial.eval ((c : F →+* Φ) f) (derivative (q.map (c : F →+* Φ))) = (c : F →+* Φ) (q.derivative.eval f)
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  set w770129 := w199858.map (residue w.valuationSubring)
  have w532320 : w770129.eval (residue w.valuationSubring t) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, w279128, e0]
    exact w190203
  have w912812 : w770129 ≠ 0 := by
    intro h
    have h' : (derivative w770129).eval (residue w.valuationSubring t) = 0 := by rw [h]; simp
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, w279128, e1] at h'
    exact (lt_irrefl (1 : ℝ≥0)) (w094685 ▸ h')
  obtain ⟨p', hp'⟩ : w770129 ∈ Polynomial.lifts (algebraMap k (ResidueField w.valuationSubring)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hc : ((w199858.coeff i : w.valuationSubring) : Φ) = c (q.coeff i) := by
      have := congrArg (fun p => Polynomial.coeff p i) w634340
      simpa [coeff_map] using this
    have hm := w783713.1 (hK _ (hqc i).1 (hqc i).2)
    rw [← hc, w479805] at hm
    obtain ⟨-, hm⟩ := hm
    exact ⟨⟨_, hm⟩, by rw [coeff_map]; rfl⟩
  have hp'' : p'.map (algebraMap k (ResidueField w.valuationSubring)) = w770129 := hp'
  refine ⟨p', fun h => w912812 (by rw [← hp'', h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp'', show w915798 w (c f) = residue w.valuationSubring t from
    w479805 w t]
  exact w532320

end w439130.w611278.w561494.w905897
