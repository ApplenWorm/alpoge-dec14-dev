import P.M44884
import P.M81073
import P.M97488

noncomputable section

open MvPolynomial w439130.V.w052580 w439130.w733592

namespace w439130.w843849.w853740

theorem w891990 (f w g : RatFunc ℚ) (hw : w ≠ 0) (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X) :
    v440608 ℚ 2 v929462 f = (f * w ^ 2 / g ^ 2 / ∏ _e : Fin 2, ∏ _i : Fin 1, w) •
      (PiTensorProduct.tprod (RatFunc ℚ) fun _ : Fin 2 => w172914 ℚ 1 fun _ : Fin 1 => w :
        w187923 ℚ (RatFunc ℚ) 1 2) := by
  have h1 : w172914 ℚ 1 (fun _ : Fin 1 => w) = g • w172914 ℚ 1 v929462 := by
    have := (exteriorPower.ιMulti (RatFunc ℚ) 1 (M := Ω[RatFunc ℚ⁄ℚ])).map_smul_univ (fun _ => g)
      (fun _ => KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    simpa [w172914, v929462, hD] using this
  have h2 := (PiTensorProduct.tprod (RatFunc ℚ) (s := fun _ : Fin 2 => ⋀[RatFunc ℚ]^1 (Ω[RatFunc ℚ⁄ℚ]))).map_smul_univ
    (fun _ => g) (fun _ => w172914 ℚ 1 v929462)
  rw [h1, v440608, h2, smul_smul]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem w904435 {L : Type} [Field L] (O : ValuationSubring L) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    (hab : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
  calc 1 = O.valuation a * O.valuation b := by rw [← map_mul, hab, map_one]
    _ ≤ O.valuation a * 1 := by gcongr; exact (O.valuation_le_one_iff _).2 hb
    _ = O.valuation a := mul_one _

theorem w040959 (O : ValuationSubring (RatFunc ℚ)) (hX : RatFunc.X ∈ O) :
    w956611.w148481 O (0 : Fin 1) w347568 := by
  refine ⟨0, (0 : Fin 1), fun i => ?_, ?_, fun _ => le_rfl⟩
  · fin_cases i
    · simp [v532100]
    · simpa [v532100] using hX
  · show O.valuation w347568 = O.valuation (aeval v532100.x w013820 / v532100.x 0 ^ 6)
    rw [w500697, v532100.x_zero, one_pow, div_one]

theorem w554802 (O : ValuationSubring (RatFunc ℚ)) (f w g : RatFunc ℚ) (l : Option (Fin 1)) (hw : w ≠ 0)
    (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    (hl : l.elim (O.valuation w = 1) fun j => w956611.w148481 O j w)
    (w573381 : O.valuation (f * w ^ 2 / g ^ 2) ^ 2 ≤ ∏ _e : Fin 2, ∏ _i : Fin 1, O.valuation w ^ l.elim 0 w956611.weight) :
    w956611.v024771 O (v440608 ℚ 2 v929462 f) := by
  refine ⟨1, fun _ => f * w ^ 2 / g ^ 2, fun _ _ _ => w, fun _ _ _ => l, fun _ _ _ => ?_, fun _ => w573381, ?_⟩
  · cases l with
    | none => exact hl
    | some j => exact Or.inl hl
  · rw [Fin.sum_univ_one]
    exact w891990 f w g hw hg hD

theorem v905599 (i : Fin 2) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ a : ℚ, algebraMap ℚ (RatFunc ℚ) a ∈ O) :
    w956611.v024771 O (v440608 ℚ 2 v929462 (coeff i)) := by
  have hi : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.1 i.2
  have hs : O.valuation w347568 ≠ 0 := (Valuation.ne_zero_iff _).2 w986713
  by_cases hX : RatFunc.X ∈ O
  · by_cases hX1 : O.valuation RatFunc.X = 1
    · have w911673 : O.valuation (6 : RatFunc ℚ) = 1 := by
        refine w904435 O (b := algebraMap ℚ (RatFunc ℚ) 6⁻¹) ?_ (hO _) ?_
        · simp
        · simp
      refine w554802 O _ w347568 (6 * RatFunc.X ^ 5) (some 0) w986713
        (mul_ne_zero (by norm_num) (pow_ne_zero _ RatFunc.X_ne_zero)) ?_ (w040959 O hX) ?_
      · rw [w347568, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, ← smul_assoc,
          nsmul_eq_mul]
        norm_num
      · simp [coeff, w956611, map_mul, map_div₀, map_pow, hX1, w911673]
        rw [sq (O.valuation w347568), ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sq]
    · have hlt : O.valuation RatFunc.X < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hX) hX1
      have hw := Valuation.map_one_add_of_lt _ hlt
      refine w554802 O _ (1 + RatFunc.X) 1 none ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero))
        one_ne_zero (by simp) hw ?_
      have w911673 : O.valuation (RatFunc.X ^ 6) < O.valuation 1 := by
        rw [map_pow, map_one]
        exact pow_lt_one₀ zero_le hlt (by norm_num)
      have hs1 : O.valuation w347568 = 1 := by
        rw [w347568, Valuation.map_sub_eq_of_lt_right _ w911673, map_one]
      simp [coeff, map_mul, map_div₀, map_pow, hw, hs1]
      exact pow_le_one₀ zero_le (pow_le_one₀ zero_le hlt.le)
  · have hgt : 1 < O.valuation RatFunc.X := lt_of_not_ge fun h => hX ((O.valuation_le_one_iff _).1 h)
    have hinv : O.valuation RatFunc.X⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hgt)).2 hgt
    have hw := Valuation.map_one_add_of_lt _ hinv
    refine w554802 O _ (1 + RatFunc.X⁻¹) (-RatFunc.X⁻¹ ^ 2) none
      ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)) (by simp [RatFunc.X_ne_zero])
      (by simp [Derivation.leibniz_inv]) hw ?_
    have w911673 : O.valuation 1 < O.valuation (RatFunc.X ^ 6) := by
      rw [map_pow, map_one]
      exact one_lt_pow₀ hgt (by norm_num)
    have w940935 : O.valuation w347568 = O.valuation RatFunc.X ^ 6 := by
      rw [w347568, Valuation.map_sub_eq_of_lt_left _ w911673, map_pow]
    simp [coeff, map_mul, map_div₀, map_pow, hw, w940935]
    refine pow_le_one₀ zero_le ?_
    rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add, div_le_one₀ (pow_pos (zero_lt_one.trans hgt) _)]
    exact pow_le_pow_right₀ hgt.le (by omega)

theorem w463426 : w956611.w778047 2 v929462 coeff := by
  have hind : AlgebraicIndependent ℚ v929462 :=
    algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
  obtain ⟨D, hD⟩ := w259096.w183720 v929462 hind
  refine ⟨one_pos, ⟨fun h => ?_, v929462, hind, fun i => ?_⟩, fun i O hO => v905599 i O hO⟩
  · have := congrArg (w021896.v905534 2 D) h
    simp [v440608, w021896.w897639, w021896.w487806, hD, coeff, w986713] at this
  · fin_cases i
    simp [v440608, coeff, v929462, smul_smul, div_eq_mul_inv]

end w439130.w843849.w853740
