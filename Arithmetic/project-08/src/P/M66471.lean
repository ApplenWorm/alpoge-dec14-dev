module

public import P.M90613

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical


private theorem w463476 {x y : WithZero (Multiplicative ℤ)} {r : ℕ} (hr : r ≠ 0)
    (h : x ^ r ≤ y ^ r) : x ≤ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hr] at h
    exact absurd (le_zero_iff.mp h) (pow_ne_zero _ hx)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe] at h
  exact WithZero.coe_le_coe.mpr ((pow_le_pow_iff_left hr).mp h)

private theorem w732905 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem w496018 (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K)) ^ (100 * n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))

private theorem w172058 (w475310 : w328202) {L L' : Type} [Field L] [Field L']
    [CharZero L] [CharZero L'] [Algebra L L'] (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (u : L)
    (hu : u ≠ 0) (φ' : L'⟦X⟧) (h' : w650034 (j₀ : L') (algebraMap L L' u) φ') :
    ∃ φ : L⟦X⟧, w650034 (j₀ : L) u φ ∧ PowerSeries.map (algebraMap L L') φ = φ' := by
  obtain ⟨P, -, hP⟩ := w475310 j₀ hj
  set φ : L⟦X⟧ := PowerSeries.mk fun n =>
    Polynomial.aeval u (P n) / (((6 * (3 * n + 1).factorial : ℕ) : L)) ^ (100 * n) with hφ
  refine ⟨φ, (hP L u φ hu).mpr fun n => ?_, ?_⟩
  · rw [hφ, coeff_mk, mul_div_cancel₀ _ (w496018 L n)]
  · ext n
    have hn := (hP L' (algebraMap L L' u) φ'
      ((map_ne_zero (algebraMap L L')).mpr hu)).mp h' n
    rw [coeff_map, hφ, coeff_mk, map_div₀, map_pow, map_natCast,
      ← Polynomial.aeval_algebraMap_apply, ← hn, mul_div_cancel_left₀ _ (w496018 L' n)]


private theorem w225757 {L L' : Type} [Field L] [Field L'] [CharZero L] [Algebra L L']
    (p : ℕ) (hp : p ≠ 0) (j₀ : ℤ) {ξ : L} (hξ : IsPrimitiveRoot ξ 12) {u' : L'}
    (h : w057407 p j₀ u') :
    ∃ u : L, w057407 p j₀ u ∧ algebraMap L L' u = u' ∧ u ≠ 0 := by
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have w911673 : ξ ^ 6 = -1 :=
    (hξ.pow_of_dvd (by norm_num : 6 ≠ 0) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have hω : (ξ ^ 4) ^ 2 + ξ ^ 4 + 1 = 0 := by
    have h3 := hξ.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 12)
    have hs := h3.geom_sum_eq_zero (by norm_num : 1 < 12 / 4)
    norm_num [Finset.sum_range_succ] at hs
    linear_combination hs
  obtain ⟨a, b, θ', h1 | h2⟩ := h
  · obtain ⟨rfl, hθ, hab, hu⟩ := h1
    have w432456 : (θ' - algebraMap L L' (ξ ^ 3)) * (θ' + algebraMap L L' (ξ ^ 3)) = 0 := by
      have : algebraMap L L' (ξ ^ 3) ^ 2 = -1 := by
        rw [← map_pow, ← pow_mul, w911673, map_neg, map_one]
      linear_combination hθ - this
    obtain ⟨θ, w257143, w129017⟩ : ∃ θ : L, θ ^ 2 + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp w432456 with h | h
      · exact ⟨ξ ^ 3, by rw [← pow_mul, w911673]; ring, (sub_eq_zero.mp h).symm⟩
      · refine ⟨-ξ ^ 3, by rw [neg_sq, ← pow_mul, w911673]; ring, ?_⟩
        rw [map_neg]; linear_combination -h
    have w539827 : (a : L) ^ 2 + (b : L) ^ 2 = p := by exact_mod_cast congrArg (Int.cast (R := L)) hab
    have w713276 : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← w539827]
      linear_combination ((a : L) - b * θ) * h0 + (b : L) ^ 2 * w257143
    refine ⟨((a : L) + b * θ) ^ 4 / (p : L) ^ 2, ⟨a, b, θ, Or.inl ⟨rfl, w257143, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have w925595 : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        w129017, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ w925595)]
    · exact div_ne_zero (pow_ne_zero _ w713276) (pow_ne_zero _ hpL)
  · obtain ⟨rfl, hθ, hab, hu⟩ := h2
    have w432456 : (θ' - algebraMap L L' (ξ ^ 4)) * (θ' - algebraMap L L' ((ξ ^ 4) ^ 2)) = 0 := by
      have e1 : algebraMap L L' (ξ ^ 4) + algebraMap L L' ((ξ ^ 4) ^ 2) = -1 := by
        rw [← map_add, show ξ ^ 4 + (ξ ^ 4) ^ 2 = -1 by linear_combination hω, map_neg, map_one]
      have e2 : algebraMap L L' (ξ ^ 4) * algebraMap L L' ((ξ ^ 4) ^ 2) = 1 := by
        rw [← map_mul, show ξ ^ 4 * (ξ ^ 4) ^ 2 = 1 by
          rw [← pow_succ', ← pow_mul]; exact hξ.pow_eq_one, map_one]
      linear_combination hθ - θ' * e1 + e2
    obtain ⟨θ, w257143, w129017⟩ : ∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp w432456 with h | h
      · exact ⟨ξ ^ 4, hω, (sub_eq_zero.mp h).symm⟩
      · refine ⟨(ξ ^ 4) ^ 2, ?_, (sub_eq_zero.mp h).symm⟩
        linear_combination ((ξ ^ 4) ^ 2 - ξ ^ 4 + 1) * hω
    have w539827 : (a : L) ^ 2 - a * b + (b : L) ^ 2 = p := by
      exact_mod_cast congrArg (Int.cast (R := L)) hab
    have w713276 : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← w539827]
      linear_combination ((a : L) - b - b * θ) * h0 + (b : L) ^ 2 * w257143
    refine ⟨((a : L) + b * θ) ^ 6 / (p : L) ^ 3, ⟨a, b, θ, Or.inr ⟨rfl, w257143, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have w925595 : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        w129017, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ w925595)]
    · exact div_ne_zero (pow_ne_zero _ w713276) (pow_ne_zero _ hpL)


private theorem w428505 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (P : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (Algebra.ofId K K') P).xRep 0 = algebraMap K K' (P.xRep 0) := by
  cases P with
  | zero => exact (map_one (algebraMap K K')).symm
  | some x y h => simp [Affine.Point.map_some]

private theorem w520120 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (p : ℕ) (T : (W.baseChange K).toAffine.Point) :
    w213862 (W.baseChange K') p (Affine.Point.map (W' := W) (Algebra.ofId K K') T) =
      algebraMap K K' (w213862 (W.baseChange K) p T) := by
  have hx : ∀ k : ℕ, (k • Affine.Point.map (W' := W) (Algebra.ofId K K') T).xRep 0 =
      algebraMap K K' ((k • T).xRep 0) := fun k => by
    rw [← map_nsmul, w428505]
  simp only [w213862, w546650, w526547, hx]
  simp [WeierstrassCurve.baseChange, map_sum, map_prod, map_ofNat]

private theorem w684110 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) : w420111 (W.baseChange K') = algebraMap K K' (w420111 W) := by
  simp [w420111, WeierstrassCurve.baseChange]

private theorem w187993 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) : w420111 (C • W) = w420111 W := by
  simp only [w420111, variableChange_c₄, variableChange_Δ]
  rcases eq_or_ne W.Δ 0 with h | h
  · simp [h]
  · field_simp


private theorem w431697 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem w419376 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (w911673 : w.valuation L 6 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 1728 = 1 := by
  have h2 := w431697 w 2
  have h3 := w431697 w 3
  push_cast at h2 h3
  obtain ⟨e2, w694113⟩ := w732905 h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, w911673])
  refine ⟨e2, w694113, ?_⟩
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, w694113]
  simp

private theorem w446550 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L (p : L) = 1 := by
  have w911673 := w431697 w 6
  push_cast at w911673
  exact w732905 w911673 (w431697 w p) (by rw [← map_mul, h])


private theorem w478984 (w170526 : w954536) {L : Type} [Field L] (j₀ : ℤ)
    (θ : L) (hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0) :
    ∃ e : (w362772 j₀ (0 : L)).toAffine.Point ≃+ (w362772 j₀ (0 : L)).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = w551388 j₀ θ (P.xRep 0) := by
  rcases hθ with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
  · have w965683 : θ ≠ 0 := by rintro rfl; norm_num at hθ
    let C : VariableChange L    := ⟨Units.mk0 θ w965683, 0, 0, 0⟩
    have hC : C • w362772       1728 (0 : L) = w362772 1728 (0 : L) := by
      have h4 : θ ^ 4 = 1 :=    by linear_combination (θ ^ 2 - 1) * hθ
      ext <;> simp [C, w362772, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      field_simp
      linear_combination -27    * h4
    have key := w170526 L (w362772 1728 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, w551388,      ↓reduceIte, Units.val_mk0, add_zero]
    linear_combination P.xRep   0 * hθ
  · have w311785 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have w965683 : θ ^ 2 ≠ 0 := by
      intro h; rw [show θ ^ 3 =     θ ^ 2 * θ by ring, h, zero_mul] at w311785; exact zero_ne_one w311785
    let C : VariableChange L :=     ⟨Units.mk0 (θ ^ 2) w965683, 0, 0, 0⟩
    have hC : C • w362772 0 (0      : L) = w362772 0 (0 : L) := by
      have h12 : (θ ^ 2) ^ 6 = 1    := by
        rw [← pow_mul, show 2 *     6 = 3 * 4 by norm_num, pow_mul, w311785, one_pow]
      ext <;> simp [C, w362772,     variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      have w683721 : θ ^ 12 = 1 :=  by rw [show 12 = 3 * 4 by norm_num, pow_mul, w311785, one_pow]
      have hinv : θ⁻¹ ^ 12 = 1 :=   by rw [inv_pow, w683721, inv_one]
      linear_combination 54 * hinv
    have key := w170526 L (w362772  0 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, w551388, Units.val_mk0, add_zero]
    norm_num
    left
    linear_combination θ * w311785

private def w474224 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (w362772 j₀ (0 : L)).toAffine.Point)
    (T : (w362772 j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → w036597 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - w551388 j₀ θ (T.xRep 0)) < 1 →
      ∃ (u : L) (φ : L⟦X⟧), w057407 p j₀ u ∧ w650034 (j₀ : L) u φ ∧
        w.valuation L (w420111 (w362772 j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (w213862 (w362772 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (w420111 (w362772 j₀ t₀) - j₀)) ≤
              w.valuation L (w420111 (w362772 j₀ t₀) - j₀) ^ μ



private theorem w186512 {L : Type} [Field L] [CharZero L] (j₀ : ℤ) (t : L)
    (hj : j₀ = 0 ∨ j₀ = 1728) (h1 : j₀ = 1728 → 1 - t ^ 2 ≠ 0) (h0 : j₀ = 0 → t ^ 3 - 1 ≠ 0) :
    w420111 (w362772 j₀ t) - j₀ =
      if j₀ = 1728 then 1728 * t ^ 2 / (1 - t ^ 2) else 1728 * t ^ 3 / (t ^ 3 - 1) := by
  rcases hj with rfl | rfl
  · have h := h0 rfl
    simp only [w420111, w362772, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring
  · have h := h1 rfl
    simp only [w420111, w362772, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_sub' (by
      intro h'; apply h; linear_combination h' / 1259712), div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring


private theorem w980050 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (hj : j₀ = 0 ∨ j₀ = 1728)
    (w911673 : w.valuation L 6 = 1) (ht : w.valuation L t₀ < 1) :
    w.valuation L (w420111 (w362772 j₀ t₀) - j₀) =
      w.valuation L t₀ ^ (if j₀ = 1728 then 2 else 3) := by
  obtain ⟨-, -, h1728⟩ := w419376 w w911673
  have hsq : w.valuation L (t₀ ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have hcu : w.valuation L (t₀ ^ 3) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have e1 : w.valuation L (1 - t₀ ^ 2) = 1 := Valuation.map_one_sub_of_lt _ hsq
  have e0 : w.valuation L (t₀ ^ 3 - 1) = 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact Valuation.map_one_sub_of_lt _ hcu
  have n1 : 1 - t₀ ^ 2 ≠ 0 := fun h => by rw [h, map_zero] at e1; exact zero_ne_one e1
  have n0 : t₀ ^ 3 - 1 ≠ 0 := fun h => by rw [h, map_zero] at e0; exact zero_ne_one e0
  rw [w186512 j₀ t₀ hj (fun _ => n1) (fun _ => n0)]
  split_ifs
  · rw [map_div₀, map_mul, h1728, e1, map_pow]; simp
  · rw [map_div₀, map_mul, h1728, e0, map_pow]; simp

private def w859187 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (w362772 j₀ (0 : L)).toAffine.Point)
    (T : (w362772 j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → w036597 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - w551388 j₀ θ (T.xRep 0)) < 1 →
      ∃ P₀ : (w362772 j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧
        (l • P₀).xRep 0 = w551388 j₀ θ (P₀.xRep 0) ∧
        (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
          w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) ∧
        ∀ k : ℕ, 0 < k → k < p →
          w.valuation L (((w362772 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1

private def w365131 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (w362772 j₀ t₀).toAffine.Point)
    (P₀ : (w362772 j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → w036597 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = w551388 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((w362772 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), w057407 p j₀ u ∧ w650034 (j₀ : L) u φ ∧
        w.valuation L (w420111 (w362772 j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (w213862 (w362772 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (w420111 (w362772 j₀ t₀) - j₀)) ≤
              w.valuation L (w420111 (w362772 j₀ t₀) - j₀) ^ μ


private theorem w070682 (w170526 : w954536) (w143018 : w574547)
    (w388331 : w142366) : w859187 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp w729210 hprime w258551 ht₀ hs w567907 hT w005232
  have hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 := by
    rcases hprime.1 with h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩]
  have w095346 : j₀ = 0 ∨ j₀ = 1728 := by rcases hθ with h | h; exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨P₀, hP₀, w337904⟩ := w388331 L w j₀ t₀ p s T w095346 hp w729210 w258551 ht₀ hs w567907 hT
  obtain ⟨e, he⟩ := w478984 w170526 j₀ θ hθ
  have w618899 : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  set m := l % p with hm
  have hm0 : m ≠ 0 := by
    intro h
    exact w618899 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := Nat.mod_lt _ hp.pos
  have w180663 : l • T = m • T := by rw [hm, ← hT, mod_addOrderOf_nsmul]
  have w464893 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  have w569619 : m • P₀ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hm0 (hP₀ ▸ hmp)
  have w772551 : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by
    rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have w687938 : P₀ ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP₀
    exact hp.ne_one hP₀.symm
  have w307765 : e P₀ ≠ 0 := (map_ne_zero_iff e e.injective).mpr w687938
  have hpQ : p • e P₀ = 0 := by rw [← map_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨-, -, hsep⟩ :=
    w143018 L w j₀ p s w095346 hp w729210 w258551 hs w567907 (m • P₀) (e P₀) (w772551 m) hpQ w569619
  have w410454 : ∀ x y : L,
      w551388 j₀ θ x - w551388 j₀ θ y = w551388 j₀ θ (x - y) := by
    intro x y; unfold w551388; split_ifs <;> ring
  have w291873 : ∀ z : L, w.valuation L (w551388 j₀ θ z) ≤ w.valuation L z := by
    intro z
    unfold w551388
    split_ifs with h
    · rw [Valuation.map_neg]
    · have w311785 : θ ^ 3 = 1 := by
        rcases hθ with h' | h'
        · exact absurd h'.1 h
        · linear_combination (θ - 1) * h'.2
      have w402597 : w.valuation L θ ≤ 1 := by
        refine w463476 (r := 3) (by norm_num) ?_
        rw [← map_pow, w311785, map_one, one_pow]
      rw [map_mul]
      calc w.valuation L θ * w.valuation L z ≤ 1 * w.valuation L z := by gcongr
        _ = w.valuation L z := one_mul _
  have hc : w.valuation L ((m • P₀).xRep 0 - (e P₀).xRep 0) < 1 := by
    have e1 := w337904 m (Nat.pos_of_ne_zero hm0) hmp
    have w694113 : w.valuation L (w551388 j₀ θ (T.xRep 0) - w551388 j₀ θ (P₀.xRep 0)) < 1 := by
      rw [w410454]
      exact lt_of_le_of_lt (w291873 _) (by simpa using w337904 1 one_pos hp.one_lt)
    have hsum : (m • P₀).xRep 0 - (e P₀).xRep 0 =
        -((m • T).xRep 0 - (m • P₀).xRep 0) + ((l • T).xRep 0 - w551388 j₀ θ (T.xRep 0)) +
          (w551388 j₀ θ (T.xRep 0) - w551388 j₀ θ (P₀.xRep 0)) := by
      rw [he P₀ w687938, w180663]; ring
    rw [hsum]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ w005232) w694113
    rwa [Valuation.map_neg]
  have w931161 : e P₀ = m • P₀ ∨ e P₀ = -(m • P₀) := by
    by_contra h
    push Not at h
    have := hsep w307765 h.1 h.2
    rw [this] at hc
    exact lt_irrefl _ hc
  have w967363 : ∀ k : ℕ, 0 < k → k < p → k • P₀ ≠ 0 := fun k hk hkp =>
    nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP₀ ▸ hkp)
  refine ⟨P₀, hP₀, ?_, fun k hk hkp => ⟨?_, w337904 k hk hkp⟩, fun k hk hkp => ?_⟩
  · rw [w464893, ← he P₀ w687938]
    rcases w931161 with h | h
    · rw [h]
    · rw [h, Affine.Point.xRep_neg]
  · exact (w143018 L w j₀ p s w095346 hp w729210 w258551 hs w567907 (k • P₀) (k • P₀) (w772551 k) (w772551 k)
      (w967363 k hk hkp)).1
  · exact (w143018 L w j₀ p s w095346 hp w729210 w258551 hs w567907 (k • P₀) (k • P₀) (w772551 k) (w772551 k)
      (w967363 k hk hkp)).2.1

private theorem w905783 (hDiv : w231652) (w601808 : w258807)
    (w215302 : w782708) (hInt : w413992) : w365131 := by
  intro L _ _ w j₀ a b l θ t₀ p T P₀ hp w729210 hprime w258551 ht₀ hT hP₀ w836948 hk w197245
  obtain ⟨u, φ, hu, hφ, hcong⟩ := w080113 hDiv w601808 w215302 hInt L w j₀ a b l θ
    t₀ p T P₀ hp w729210 hprime w258551 ht₀ hT hP₀ w836948 hk w197245
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  refine ⟨u, φ, hu, hφ, ?_, hcong⟩
  rw [w980050 w j₀ t₀ hj (w446550 w p w258551).1 ht₀]
  exact pow_lt_one₀ zero_le ht₀ (by split_ifs <;> norm_num)

private theorem w952603 (w170526 : w954536) (hDiv : w231652)
    (w143018 : w574547) (w388331 : w142366) (w601808 : w258807)
    (w215302 : w782708) (hInt : w413992) : w474224 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp w729210 hprime w258551 ht₀ hs w567907 hT w005232
  obtain ⟨P₀, hP₀, w836948, hk, w197245⟩ :=
    w070682 w170526 w143018 w388331 L w j₀ a b l θ t₀ p s T hp w729210 hprime w258551 ht₀ hs w567907 hT w005232
  exact w905783 hDiv w601808 w215302 hInt L w j₀ a b l θ t₀ p T P₀ hp w729210 hprime w258551 ht₀
    hT hP₀ w836948 hk w197245

private theorem w629106 (w170526 : w954536)
    (w475310 : w328202) (hNF : w613502) (w686241 : w939640)
    (w044080 : w023182) (w977455 : w474224) : w124045 := by
  intro F L _ _ _ _ W p T w ξ hΔ hp w729210 hT hξ w636541
  obtain ⟨j₀, a, b, l, θ, hprime, w337904, w590955⟩ := w044080 F L W p T w ξ hΔ hp w729210 hT hξ w636541
  have w095346 : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨w258551, w695678, -⟩ := w636541
  obtain ⟨w911673, -⟩ := w446550 w p w258551
  obtain ⟨-, -, h1728⟩ := w419376 w w911673
  have w701094 : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have w005394 : w420111 (W.baseChange L) = algebraMap F L (W.c₄ ^ 3 / W.Δ) := w684110 W
  have hc₄ : j₀ = 1728 → (W.baseChange L).c₄ ≠ 0 := by
    rintro rfl h0
    have : w420111 (W.baseChange L) = 0 := by simp [w420111, h0]
    rw [this] at w337904
    norm_num [h1728] at w337904
  have w857313 : j₀ = 0 → (W.baseChange L).c₆ ≠ 0 := by
    rintro rfl h0
    have : w420111 (W.baseChange L) = 1728 := by
      rw [w420111, div_eq_iff w701094]
      linear_combination ((W.baseChange L).c_relation).symm + (W.baseChange L).c₆ * h0
    rw [this] at w337904
    norm_num [h1728] at w337904
  obtain ⟨L', _, _, _, w', r, t₀, C, s, hr, w107972, ht₀, hC, hs, w567907⟩ :=
    hNF L (W.baseChange L) w j₀ p w701094 hp w095346 hc₄ w857313 w911673 (w005394 ▸ w695678) w337904
  obtain ⟨ε, hε⟩ := w170526 L' ((W.baseChange L).baseChange L') C
  let w193074 : ((W.baseChange L).baseChange L').toAffine.Point :=
    Affine.Point.map (W' := W.baseChange L) (Algebra.ofId L L') T
  have w789315 : w193074.xRep 0 = algebraMap L L' (T.xRep 0) := w428505 (W.baseChange L) T
  have w309864 : addOrderOf w193074 = p := by
    rw [← hT]
    exact addOrderOf_injective _ (Affine.Point.map_injective _) T
  let T' := ε.symm w193074
  have w918644 : (ε T').xRep 0 = algebraMap L L' (T.xRep 0) := by
    simp only [T', AddEquiv.apply_symm_apply, w789315]
  have w651534 : addOrderOf T' = p := by
    rw [← w309864]
    exact addOrderOf_injective ε.symm.toAddMonoidHom ε.symm.injective w193074
  have w005232 := w590955 L' w' r t₀ C ε T' hr w107972 ht₀ hC hε w918644
  have w727411 : w'.valuation L' (6 * p : L') = 1 := by
    have := w107972 (6 * p : L)
    rw [w258551, one_pow, map_mul, map_natCast, map_ofNat] at this
    exact this
  have w973036 : w036597 p j₀ a b l (algebraMap L L' θ) := by
    obtain ⟨h1 | h2, hd⟩ := hprime
    · obtain ⟨e1, e2, w694113, w033666⟩ := h1
      refine ⟨Or.inl ⟨e1, ?_, w694113, w033666⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, e2, map_zero]
    · obtain ⟨e1, e2, w694113, w033666⟩ := h2
      refine ⟨Or.inr ⟨e1, ?_, w694113, w033666⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, ← map_add, e2, map_zero]
  have key := w977455 L' w' j₀ a b l (algebraMap L L' θ) t₀ p s
  rw [← hC] at key
  obtain ⟨u', φ', hu', hφ', -, w244077⟩ := key T' hp w729210 w973036 w727411 ht₀ hs w567907 w651534 w005232
  have w888221 : ((W.baseChange L).baseChange L').Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr w701094
  have w513829 : w420111 (C • (W.baseChange L).baseChange L') =
      algebraMap L L' (w420111 (W.baseChange L)) := by
    rw [w187993, w684110]
  have hQ : w213862 (C • (W.baseChange L).baseChange L') p T' =
      algebraMap L L' (w213862 (W.baseChange L) p T) := by
    rw [w686241 L' ((W.baseChange L).baseChange L') C ε p T' w888221 hε hp w651534]
    simp only [T', AddEquiv.apply_symm_apply]
    exact w520120 (W.baseChange L) p T
  obtain ⟨u, hu, w428092, hu0⟩ := w225757 p hp.ne_zero j₀ hξ hu'
  rw [← w428092] at hφ'
  obtain ⟨φ, hφ, w009957⟩ := w172058 w475310 j₀ w095346 u hu0 φ' hφ'
  refine ⟨j₀, u, φ, hu, hφ, w337904, fun μ => ⟨?_, ?_⟩⟩
  · obtain ⟨c1, -⟩ := w244077 μ
    rw [← w009957, coeff_map, w107972] at c1
    exact w463476 hr.ne' (by rwa [one_pow])
  · obtain ⟨-, c2⟩ := w244077 μ
    have w175550 : ((j₀ : ℤ) : L') = algebraMap L L' (j₀ : L) := (map_intCast _ _).symm
    rw [hQ, w513829, ← w009957, trunc_map, w175550, ← map_sub, Polynomial.eval_map,
      ← map_sub (algebraMap L L') (w420111 (W.baseChange L)) (j₀ : L), Polynomial.eval₂_at_apply,
      ← map_sub, w107972, w107972, ← pow_mul, mul_comm, pow_mul] at c2
    exact w463476 hr.ne' c2

theorem w656567 : w262816 :=
  fun w170526 w475310 hNF w686241 w044080 hDiv w143018 w388331 w601808 w215302 hInt =>
    w629106 w170526 w475310 hNF w686241 w044080
      (w952603 w170526 hDiv w143018 w388331 w601808 w215302 hInt)

end w387988
