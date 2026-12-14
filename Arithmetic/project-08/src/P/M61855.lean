module
public import P.M49856

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace w660059

section w032377

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma w704770 {a b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0) (h : a < b) :
    c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.2 hc)

private lemma w856681 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have := mul_lt_one_of_lt_of_le hlt hb
  rw [h] at this
  exact lt_irrefl _ this

private lemma w729887 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  exact_mod_cast this

lemma w419376 (p : ℕ) (w911673 : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have h2 := w729887 w 2
  have h3 := w729887 w 3
  have hp := w729887 w p
  push_cast at h2 h3
  have e : (6 * p : L) = 2 * (3 * p) := by ring
  rw [e, map_mul, map_mul] at w911673
  have w444877 : w.valuation L 3 * w.valuation L (p : L) ≤ 1 := mul_le_one' h3 hp
  have a2 := w856681 h2 w444877 w911673
  rw [a2, one_mul] at w911673
  exact ⟨a2, w856681 h3 hp w911673, by rw [mul_comm] at w911673; exact w856681 hp h3 w911673⟩

end w032377

section Points

variable {L : Type} [Field L]

noncomputable def w987397 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x _ _ => 12 * x + E.b₂

noncomputable def w284548 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => 2 * y + E.a₁ * x + E.a₃

lemma w684420 (E : WeierstrassCurve L) (P : E.toAffine.Point) :
    w987397 E (-P) = w987397 E P ∧ w284548 E (-P) = -w284548 E P := by
  cases P with
  | zero => exact ⟨rfl, by simp [w284548]; rfl⟩
  | some x y h =>
    refine ⟨rfl, ?_⟩
    show 2 * E.toAffine.negY x y + E.a₁ * x + E.a₃ = -(2 * y + E.a₁ * x + E.a₃)
    simp only [Affine.negY]
    ring

private lemma w284465 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    432 * w284548 E P ^ 2 = w987397 E P ^ 3 - 3 * E.c₄ * w987397 E P - 2 * E.c₆ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have he := h.1
    rw [Affine.equation_iff] at he
    simp only [w987397, w284548, c₄, c₆, b₂, b₄, b₆]
    linear_combination 1728 * he

lemma w139180 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    w987397 E P = 12 * P.xRep 0 + E.b₂ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => simp [w987397, Affine.Point.xRep_some]

variable [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (E : WeierstrassCurve L) (p : ℕ)

structure w652785 : Prop where
  hΔ : E.Δ ≠ 0
  hp : p.Prime
  w729210 : 5 ≤ p
  w911673 : w.valuation L (6 * p : L) = 1
  hc : w.valuation L (E.c₄ ^ 3) ≤ w.valuation L E.Δ

variable {w E p}

lemma w388860 (hI : w358920) (hG : w652785 w E p)
    (P : E.toAffine.Point) (hP : p • P = 0) :
    w.valuation L (w987397 E P) ^ 6 ≤ w.valuation L E.Δ ∧
      w.valuation L (w284548 E P) ^ 4 ≤ w.valuation L E.Δ := by
  cases P with
  | zero => simp [w987397, w284548]
  | some x y h =>
    obtain ⟨h1, h2⟩ := hI L E w p x y h hG.hΔ hG.hp hG.w911673 hG.hc hP
    rw [map_pow] at h1 h2
    exact ⟨h1, h2⟩

lemma w058163 (w513829 : w553833) (hG : w652785 w E p)
    (P Q : E.toAffine.Point) (hP : p • P = 0) (hQ : p • Q = 0) (hP0 : P ≠ 0) (w307765 : Q ≠ 0)
    (hX : w.valuation L (w987397 E P - w987397 E Q) ^ 6 < w.valuation L E.Δ)
    (hY : w.valuation L (w284548 E P - w284548 E Q) ^ 4 < w.valuation L E.Δ) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl w307765
    | some x₂ y₂ h₂ =>
      have ex : 12 * (x₁ - x₂) = w987397 E (.some x₁ y₁ h₁) - w987397 E (.some x₂ y₂ h₂) := by
        simp only [w987397]; ring
      have w445233 : 2 * (y₁ - y₂) + E.a₁ * (x₁ - x₂) =
          w284548 E (.some x₁ y₁ h₁) - w284548 E (.some x₂ y₂ h₂) := by
        simp only [w284548]; ring
      obtain ⟨rfl, rfl⟩ := w513829 L E w p x₁ y₁ x₂ y₂ h₁ h₂ hG.hΔ hG.hp hG.w911673 hG.hc hP hQ
        (by rw [ex, map_pow]; exact hX) (by rw [w445233, map_pow]; exact hY)
      rfl

private lemma w016733 (hG : w652785 w E p) (P : E.toAffine.Point) (hP : p • P = 0)
    (hP0 : P ≠ 0) : P ≠ -P := by
  intro h
  have h2 : (2 : ℕ) • P = 0 := by rw [two_nsmul]; nth_rewrite 2 [h]; exact add_neg_cancel P
  have hodd : Odd p := hG.hp.odd_of_ne_two (by have := hG.w729210; omega)
  obtain ⟨k, hk⟩ := hodd
  have : p • P = P := by rw [hk, add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  exact hP0 (this.symm.trans hP)

lemma w838017 (hI : w358920) (w513829 : w553833)
    (hG : w652785 w E p) (P : E.toAffine.Point) (hP : p • P = 0) (hP0 : P ≠ 0) :
    w.valuation L (w284548 E P) ^ 4 = w.valuation L E.Δ := by
  refine le_antisymm (w388860 hI hG P hP).2 (not_lt.1 fun hlt => ?_)
  have w647932 : w.valuation L E.Δ ≠ 0 := by simpa using hG.hΔ
  refine w016733 hG P hP hP0 (w058163 w513829 hG P (-P) hP (by rw [smul_neg, hP, neg_zero])
    hP0 (neg_ne_zero.2 hP0) ?_ ?_)
  · rw [(w684420 E P).1, sub_self, map_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 w647932
  · rw [(w684420 E P).2, sub_neg_eq_add, ← two_mul, map_mul,
      (w419376 w p hG.w911673).1, one_mul]
    exact hlt

end Points

section Action

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)}

noncomputable def w063193 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Affine.Point.map (W' := W) (σ : L →ₐ[F] L)

omit [NumberField L] in
lemma w746825 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    σ (W.baseChange L).b₂ = (W.baseChange L).b₂ ∧ σ (W.baseChange L).a₁ = (W.baseChange L).a₁ ∧
    σ (W.baseChange L).a₃ = (W.baseChange L).a₃ ∧ σ (W.baseChange L).c₄ = (W.baseChange L).c₄ ∧
    σ (W.baseChange L).c₆ = (W.baseChange L).c₆ ∧ σ (W.baseChange L).Δ = (W.baseChange L).Δ := by
  simp only [WeierstrassCurve.baseChange, map_b₂, map_a₁, map_a₃, map_c₄, map_c₆, map_Δ,
    AlgEquiv.commutes, and_self]

lemma w353980 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    w987397 _ (w063193 W σ P) = σ (w987397 _ P) ∧
      w284548 _ (w063193 W σ P) = σ (w284548 _ P) := by
  obtain ⟨hb, w350689, w773225, -⟩ := w746825 W σ
  cases P with
  | zero => exact ⟨by simp [w063193, w987397]; rfl, by simp [w063193, w284548]; rfl⟩
  | some x y h =>
    refine ⟨?_, ?_⟩
    · show 12 * σ x + (W.baseChange L).b₂ = σ (12 * x + (W.baseChange L).b₂)
      rw [map_add, map_mul, hb, map_ofNat]
    · show 2 * σ y + (W.baseChange L).a₁ * σ x + (W.baseChange L).a₃ =
        σ (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃)
      rw [map_add, map_add, map_mul, map_mul, w350689, w773225, map_ofNat]

omit [NumberField L] in
lemma w416823 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) : w063193 W σ P ≠ 0 := by
  intro h
  apply hP
  apply Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [map_zero]
  exact h

private lemma w291652 {σ : L ≃ₐ[F] L} (hσ : w908950 w σ) {z : L}
    (hz : w.valuation L z = 1) : w.valuation L (σ z) = 1 := by
  have e : σ z = z + (σ z - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hz]; exact hσ z hz.le)]
  exact hz

lemma w162022 (W : WeierstrassCurve F) {σ : L ≃ₐ[F] L} (hσ : w908950 w σ)
    (hΔ : (W.baseChange L).Δ ≠ 0) {a : L} {k : ℕ}
    (ha : w.valuation L a ^ k = w.valuation L (W.baseChange L).Δ) :
    w.valuation L (σ a) ^ k = w.valuation L (W.baseChange L).Δ := by
  have w647932 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hΔ
  have h1 : w.valuation L (a ^ k / (W.baseChange L).Δ) = 1 := by
    rw [map_div₀, map_pow, ha, div_self w647932]
  have h2 := w291652 hσ h1
  rw [map_div₀, map_pow, (w746825 W σ).2.2.2.2.2] at h2
  rw [map_div₀, map_pow] at h2
  rwa [div_eq_one_iff_eq w647932] at h2

private lemma w967570 {σ : L ≃ₐ[F] L} (hσ : w908950 w σ) {a b : L} (hb : b ≠ 0)
    (hab : w.valuation L a ≤ w.valuation L b) (hvb : w.valuation L (σ b) = w.valuation L b) :
    w.valuation L (σ a - σ b / b * a) < w.valuation L b := by
  have w842649 : w.valuation L b ≠ 0 := by simpa using hb
  have w359668 : σ b ≠ 0 := by intro h; rw [h, map_zero] at hvb; exact w842649 hvb.symm
  have hz : w.valuation L (a / b) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hab zero_le
  have w660186 := hσ (a / b) hz
  rw [map_div₀] at w660186
  have e : σ a - σ b / b * a = σ b * (σ a / σ b - a / b) := by field_simp
  rw [e, map_mul, hvb]
  simpa using w704770 w842649 w660186

end Action


section w981365

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma w812569 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a + b) ^ n < D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n) ha

private lemma w355331 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a + b) ^ n ≤ D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n).trans hb
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n).trans ha

private lemma w034535 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a - b) ^ n < D := by
  rw [sub_eq_add_neg]
  exact w812569 ha (by rwa [Valuation.map_neg])

private lemma w500817 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a - b) ^ n ≤ D := by
  rw [sub_eq_add_neg]
  exact w355331 ha (by rwa [Valuation.map_neg])

private lemma w397786 (x : WithZero (Multiplicative ℤ)) (m n : ℕ) :
    (x ^ m) ^ n = x ^ (m * n) := (pow_mul x m n).symm

end w981365

lemma w626863 (hI : w358920) (w513829 : w553833)
    {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {E : WeierstrassCurve L}
    {p : ℕ} (hG : w652785 w E p) (T : E.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ w.valuation L (w987397 E (k • T)) ^ 6 = w.valuation L E.Δ := by
  set D := w.valuation L E.Δ with hD
  have hD0 : D ≠ 0 := by simpa [hD] using hG.hΔ
  have w729210 := hG.w729210
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have w404670 : T ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hT
    omega
  have w791868 : p • (2 • T) = 0 := by rw [smul_comm, hpT, smul_zero]
  have w687267 : 2 • T ≠ 0 := by
    intro h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  obtain ⟨h2, h3, -⟩ := w419376 w p hG.w911673
  by_contra w713276
  push Not at w713276
  have hX1 : w.valuation L (w987397 E T) ^ 6 < D := by
    have h1 := w713276 1 (Or.inl rfl)
    rw [one_nsmul] at h1
    exact lt_of_le_of_ne (w388860 hI hG T hpT).1 h1
  have hX2 : w.valuation L (w987397 E (2 • T)) ^ 6 < D :=
    lt_of_le_of_ne (w388860 hI hG _ w791868).1 (w713276 2 (Or.inr rfl))
  have w833170 : w.valuation L E.c₄ ^ 6 ≤ D ^ 2 := by
    have hc := hG.hc
    rw [map_pow] at hc
    have := pow_le_pow_left₀ zero_le hc 2
    rwa [w397786] at this
  have w570746 : ∀ X : L, w.valuation L X ^ 6 < D → w.valuation L (X ^ 3) ^ 2 < D := by
    intro X hX
    rw [map_pow, w397786]
    exact hX
  have w220495 : ∀ X : L, w.valuation L X ^ 6 < D →
      w.valuation L (3 * (E.c₄ * X)) ^ 2 < D := by
    intro X hX
    rw [map_mul, h3, one_mul, map_mul]
    refine lt_of_pow_lt_pow_left₀ 3 zero_le ?_
    calc ((w.valuation L E.c₄ * w.valuation L X) ^ 2) ^ 3
        = w.valuation L E.c₄ ^ 6 * w.valuation L X ^ 6 := by
          rw [w397786, mul_pow]
      _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
      _ < D ^ 2 * D := mul_lt_mul_of_pos_left hX (pow_pos (zero_lt_iff.2 hD0) 2)
      _ = D ^ 3 := by rw [← pow_succ]
  have e : (432 : L) * ((w284548 E T - w284548 E (2 • T)) * (w284548 E T + w284548 E (2 • T))) =
      (w987397 E T ^ 3 + -(w987397 E (2 • T) ^ 3)) +
        (-(3 * (E.c₄ * w987397 E T)) + 3 * (E.c₄ * w987397 E (2 • T))) := by
    linear_combination w284465 E T w404670 - w284465 E (2 • T) w687267
  have w178798 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3,
      one_pow, one_pow, mul_one]
  have hrhs : w.valuation L ((w987397 E T ^ 3 + -(w987397 E (2 • T) ^ 3)) +
      (-(3 * (E.c₄ * w987397 E T)) + 3 * (E.c₄ * w987397 E (2 • T)))) ^ 2 < D :=
    w812569 (w812569 (w570746 _ hX1) (by rw [Valuation.map_neg]; exact w570746 _ hX2))
      (w812569 (by rw [Valuation.map_neg]; exact w220495 _ hX1) (w220495 _ hX2))
  rw [← e, map_mul, w178798, one_mul, map_mul, mul_pow] at hrhs
  have w108647 := w388860 hI hG T hpT
  have w223580 := w388860 hI hG _ w791868
  rcases lt_or_eq_of_le (w500817 w108647.2 w223580.2) with hA | hA
  · have h := w058163 w513829 hG T (2 • T) hpT w791868 w404670 w687267 (w034535 hX1 hX2) hA
    apply w404670
    calc T = 2 • T - T := by rw [two_nsmul, add_sub_cancel_right]
      _ = 0 := by rw [← h, sub_self]
  rcases lt_or_eq_of_le (w355331 w108647.2 w223580.2) with hB | hB
  · have h := w058163 w513829 hG T (-(2 • T)) hpT (by rw [smul_neg, w791868, neg_zero]) w404670
      (neg_ne_zero.2 w687267) (by rw [(w684420 E _).1]; exact w034535 hX1 hX2)
      (by rw [(w684420 E _).2, sub_neg_eq_add]; exact hB)
    have w369358 : (3 : ℕ) • T = 0 := by
      calc (3 : ℕ) • T = T + 2 • T := by rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]
        _ = -(2 • T) + 2 • T := by rw [← h]
        _ = 0 := neg_add_cancel _
    have hd := addOrderOf_dvd_of_nsmul_eq_zero w369358
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsq := pow_lt_pow_left₀ hrhs zero_le two_ne_zero
  rw [mul_pow, w397786, w397786, hA, hB, sq] at hsq
  exact lt_irrefl _ hsq


section Character

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

lemma w486083 (hI : w358920) (hG : w652785 w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : w908950 w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (w640087 : w.valuation L (w987397 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (w987397 _ (w063193 W σ P) -
        w987397 _ (w063193 W σ P₀) / w987397 _ P₀ * w987397 _ P) <
      w.valuation L (w987397 _ P₀) := by
  have w647932 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : w987397 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at w640087; exact w647932 w640087.symm
  have hab : w.valuation L (w987397 _ P) ≤ w.valuation L (w987397 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [w640087]; exact (w388860 hI hG P hP).1
  have hvb : w.valuation L (σ (w987397 _ P₀)) = w.valuation L (w987397 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1 ?_
    rw [w640087]; exact w162022 W hσ hG.hΔ w640087
  rw [(w353980 W σ P).1, (w353980 W σ P₀).1]
  exact w967570 hσ hb hab hvb

lemma w899252 (hI : w358920) (w513829 : w553833)
    (hG : w652785 w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : w908950 w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (hP₀ : p • P₀ = 0) (w634209 : P₀ ≠ 0)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (w284548 _ (w063193 W σ P) -
        w284548 _ (w063193 W σ P₀) / w284548 _ P₀ * w284548 _ P) <
      w.valuation L (w284548 _ P₀) := by
  have w896554 := w838017 hI w513829 hG P₀ hP₀ w634209
  have w647932 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : w284548 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at w896554; exact w647932 w896554.symm
  have hab : w.valuation L (w284548 _ P) ≤ w.valuation L (w284548 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le ?_
    rw [w896554]; exact (w388860 hI hG P hP).2
  have hvb : w.valuation L (σ (w284548 _ P₀)) = w.valuation L (w284548 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1 ?_
    rw [w896554]; exact w162022 W hσ hG.hΔ w896554
  rw [(w353980 W σ P).2, (w353980 W σ P₀).2]
  exact w967570 hσ hb hab hvb

end Character

end w660059

end w387988
