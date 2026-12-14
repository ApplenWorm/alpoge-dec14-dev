module

public import P.M57350

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial

private lemma w908419 {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

private lemma w620896 {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) :
    a * b < 1 := by
  nlinarith

private lemma w907364 {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) :
    a * b < 1 := by
  nlinarith

private def w468873 {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (w573381 : IsNonarchimedean v) : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    change v (a * b) ≤ 1
    rw [map_mul]
    exact w908419 ha (v.nonneg b) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (w573381 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private lemma w204374 {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (w573381 : IsNonarchimedean v) (A B z₀ z₁ : L) (hA : v A ≤ 1) (hB : v B ≤ 1)
    (hΔ : v (-16 * (4 * A ^ 3 + 27 * B ^ 2)) = 1) (hz₀ : v z₀ ≤ 1) (hz₁ : v z₁ ≤ 1)
    (h₀ : v (z₀ ^ 2 - 2 * A * z₀ - 4 * B * z₁ + A ^ 2) < 1)
    (h₁ : v (2 * z₁ * z₀ + 2 * A * z₁ + 4 * B) < 1) (h₂ : v (z₁ ^ 2 - 4 * z₀) < 1) : False := by
  let O := w468873 v w573381
  let W' : WeierstrassCurve O := ⟨0, 0, 0, ⟨A, hA⟩, ⟨B, hB⟩⟩
  have c₂ : ((2 : O) : L) = 2 := map_ofNat O.subtype 2
  have c₄ : ((4 : O) : L) = 4 := map_ofNat O.subtype 4
  have w509120 : ((8 : O) : L) = 8 := map_ofNat O.subtype 8
  have w194182 : ((27 : O) : L) = 27 := map_ofNat O.subtype 27
  have w221372 : ((W'.Δ : O) : L) = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, c₂, c₄, w509120, w194182]
    ring
  have w713276 : ((W'.Δ : O) : L) ≠ 0 := by
    intro h
    rw [w221372] at h
    rw [h, map_zero] at hΔ
    exact zero_ne_one hΔ
  have hinv : ((W'.Δ : O) : L)⁻¹ ∈ O := by
    change v _ ≤ 1
    rw [map_inv₀, w221372, hΔ, inv_one]
  have : W'.IsElliptic := ⟨⟨⟨W'.Δ, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ w713276),
    Subtype.ext (inv_mul_cancel₀ w713276)⟩, rfl⟩⟩
  have key := congrArg Subtype.val
    (W'.addSubMapCoeff_condition ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] 2)
  rw [Fin.sum_univ_three] at key
  have e₀ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 0) : O) : L) =
      z₀ ^ 2 - 2 * A * z₀ - 4 * B * z₁ + A ^ 2 := by
    simp [addSubMap, W', WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, c₂, c₄]
  have e₁ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 1) : O) : L) =
      2 * z₁ * z₀ + 2 * A * z₁ + 4 * B := by
    simp [addSubMap, W', WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, c₂, c₄]
  have e₂ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 2) : O) : L) = z₁ ^ 2 - 4 * z₀ := by
    simp [addSubMap, c₄]
  simp only [Subring.coe_add, Subring.coe_mul, e₀, e₁, e₂] at key
  have hc : ∀ c : O, v (c : L) ≤ 1 := fun c => c.2
  have small : ∀ (c : O) (f : L), v f < 1 → v ((c : L) * f) < 1 := fun c f hf => by
    rw [map_mul]
    exact w620896 (hc c) (v.nonneg f) hf
  have : v (1 : L) < 1 := by
    simp only [Fin.isValue, Matrix.cons_val, OneMemClass.coe_one, one_pow] at key
    rw [← key]
    refine lt_of_le_of_lt (w573381 _ _) (max_lt (lt_of_le_of_lt (w573381 _ _) (max_lt ?_ ?_)) ?_)
    · exact small _ _ h₀
    · exact small _ _ h₁
    · exact small _ _ h₂
  simp at this

private lemma w038081 {G : Type*} [AddGroup G] {T : G} {p : ℕ}
    (hT : addOrderOf T = p) (hp : 0 < p) (c : ℤ) (hc : c • T ≠ 0) :
    ∃ k ∈ Finset.Ico 1 p, c • T = k • T := by
  have h0 : 0 ≤ c % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : c % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  have hk : ((c % p).toNat : ℤ) = c % p := Int.toNat_of_nonneg h0
  have heq : c • T = (c % p).toNat • T := by
    rw [← natCast_zsmul, hk, ← mod_addOrderOf_zsmul T c, hT]
  refine ⟨(c % p).toNat, Finset.mem_Ico.2 ⟨?_, by omega⟩, heq⟩
  rcases Nat.eq_zero_or_pos (c % p).toNat with h | h
  · rw [h, zero_smul] at heq
    exact absurd heq hc
  · exact h

private lemma w985936 {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (w573381 : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  w573381.apply_natCast_le_one (by simp) (by simp)

private lemma w138152 {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (w573381 : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (w729210 : 5 ≤ p) (hvp : v (p : L) < 1) :
    v (6 : L) = 1 := by
  have w911673 : v (6 : L) ≤ 1 := by exact_mod_cast w985936 v w573381 6
  refine le_antisymm w911673 (not_lt.1 fun hlt => ?_)
  have hnd : ¬ p ∣ 6 := fun hd => by
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p
    · norm_num at hd
    · norm_num at hp
  have hcop : Nat.Coprime 6 p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hL : (s : L) * 6 + (t : L) * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → L) hst
  have hint : ∀ n : ℤ, v (n : L) ≤ 1 := fun n =>
    w573381.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
  have : v (1 : L) < 1 := by
    rw [← hL]
    refine lt_of_le_of_lt (w573381 _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact w620896 (hint s) (v.nonneg _) hlt
    · exact w620896 (hint t) (v.nonneg _) hvp
  simp at this

private lemma w640782 {L : Type} [Field L] {W : WeierstrassCurve L}
    {P : W.toAffine.Point} (hP : P ≠ 0) : ∃ x y h, P = Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

private lemma w650275 {L : Type} [Field L] (W : WeierstrassCurve L) (δ x y : L)
    (h : W.toAffine.Nonsingular x y) :
    w615849 W δ (Point.some x y h) = (36 * x + 3 * W.b₂) / δ ^ 2 := by
  simp [w615849, Point.xRep]

theorem w067603 : w077151 := by
  intro L _ v W δ p T w573381 hΔ hp w729210 hvp hc₄ hδ hT hint a b ha hb w740289
  classical
  by_contra w713276
  rw [not_or] at w713276
  obtain ⟨w621076, w914654⟩ := w713276
  have hX : ∀ c : ℤ, c • T ≠ 0 → v (w615849 W δ (c • T)) ≤ 1 := by
    intro c hc
    obtain ⟨k, hk, w960916⟩ := w038081 hT hp.pos c hc
    rw [w960916]
    exact hint k hk
  have w081924 : a • T + b • T ≠ 0 := fun h => w914654 (eq_neg_of_add_eq_zero_left h)
  have hsub : a • T - b • T ≠ 0 := fun h => w621076 (sub_eq_zero.mp h)
  have hX₃ := hX (a + b) (by rwa [add_zsmul])
  have w298278 := hX (a - b) (by rwa [sub_zsmul])
  rw [add_zsmul] at hX₃
  rw [sub_zsmul, ← sub_eq_add_neg] at w298278
  have hX₁ := hX a ha
  have hX₂ := hX b hb
  obtain ⟨t, -, w082701⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (a • T) (b • T)
  obtain ⟨x₁, y₁, h₁, e₁⟩ := w640782 ha
  obtain ⟨x₂, y₂, h₂, e₂⟩ := w640782 hb
  obtain ⟨x₃, y₃, h₃, e₃⟩ := w640782 w081924
  obtain ⟨x₄, y₄, h₄, e₄⟩ := w640782 hsub
  rw [e₃, e₄, e₁, e₂, Point.sym2x_some_some, Point.addSubMap_sym2x_some_some] at w082701
  rw [e₁, w650275] at hX₁ w740289
  rw [e₂, w650275] at hX₂ w740289
  rw [e₃, w650275] at hX₃
  rw [e₄, w650275] at w298278
  have q₀ := congrFun w082701 0
  have q₁ := congrFun w082701 1
  have q₂ := congrFun w082701 2
  simp only [Fin.isValue, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at q₀ q₁ q₂
  rw [mul_one] at q₂
  subst q₂
  have w522544 : δ ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hδ]; ring)
  have w684780 : 0 < v W.Δ := v.pos hΔ
  have w576830 : v δ ^ 12 = v W.Δ := by rw [← map_pow, hδ]
  have w083233 : ∀ n : ℕ, v (n : L) ≤ 1 := w985936 v w573381
  set X₁ := (36 * x₁ + 3 * W.b₂) / δ ^ 2 with w172908
  set X₂ := (36 * x₂ + 3 * W.b₂) / δ ^ 2 with w017075
  set X₃ := (36 * x₃ + 3 * W.b₂) / δ ^ 2 with w468001
  set X₄ := (36 * x₄ + 3 * W.b₂) / δ ^ 2 with w118079
  set A := -27 * W.c₄ / δ ^ 4 with w948971
  set B := -54 * W.c₆ / δ ^ 6 with w332491
  have hA : v A ≤ 1 := by
    have w353514 : v (27 : L) ≤ 1 := by exact_mod_cast w083233 27
    have : v A ^ 3 ≤ 1 := by
      rw [w948971, map_div₀, map_mul, v.map_neg, div_pow, map_pow, ← pow_mul, mul_pow,
        show 4 * 3 = 12 by rfl, w576830, div_le_one w684780]
      calc v 27 ^ 3 * v W.c₄ ^ 3 ≤ 1 * v W.Δ :=
            mul_le_mul (pow_le_one₀ (v.nonneg _) w353514) hc₄ (by positivity) zero_le_one
        _ = v W.Δ := one_mul _
    exact (pow_le_one_iff_of_nonneg (v.nonneg A) (by norm_num)).1 this
  have hB : v B ≤ 1 := by
    have w666177 : v (54 : L) ≤ 1 := by exact_mod_cast w083233 54
    have h1728 : v (1728 : L) ≤ 1 := by exact_mod_cast w083233 1728
    have w857313 : v W.c₆ ^ 2 ≤ v W.Δ := by
      have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 + -(1728 * W.Δ) := by linear_combination W.c_relation
      rw [← map_pow, hrel]
      refine (w573381 _ _).trans (max_le ?_ ?_)
      · rw [map_pow]; exact hc₄
      · rw [v.map_neg, map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) h1728)
    have : v B ^ 2 ≤ 1 := by
      rw [w332491, map_div₀, map_mul, v.map_neg, div_pow, map_pow, ← pow_mul, mul_pow,
        show 6 * 2 = 12 by rfl, w576830, div_le_one w684780]
      calc v 54 ^ 2 * v W.c₆ ^ 2 ≤ 1 * v W.Δ :=
            mul_le_mul (pow_le_one₀ (v.nonneg _) w666177) w857313 (by positivity) zero_le_one
        _ = v W.Δ := one_mul _
    exact (pow_le_one_iff_of_nonneg (v.nonneg B) (by norm_num)).1 this
  have hdisc : v (-16 * (4 * A ^ 3 + 27 * B ^ 2)) = 1 := by
    have hu : δ ^ 12 * (δ ^ 12)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ w522544)
    have : -16 * (4 * A ^ 3 + 27 * B ^ 2) = 6 ^ 12 := by
      rw [w948971, w332491]
      linear_combination (-1259712 / δ ^ 12) * W.c_relation - (6 ^ 12 / δ ^ 12) * hδ +
        6 ^ 12 * hu
    rw [this, map_pow, w138152 v w573381 hp w729210 hvp, one_pow]
  have id₂ : (X₁ + X₂) ^ 2 - 4 * (X₁ * X₂) = (X₁ - X₂) ^ 2 := by ring
  have w741842 : (X₁ * X₂) ^ 2 - 2 * A * (X₁ * X₂) - 4 * B * (X₁ + X₂) + A ^ 2 =
      (X₁ - X₂) ^ 2 * (X₃ * X₄) := by
    rw [w172908, w017075, w468001, w118079, w948971, w332491, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    linear_combination (-(36 ^ 4 / δ ^ 8)) * q₀ - (36 ^ 3 * 3 * W.b₂ / δ ^ 8) * q₁ +
      (419904 / δ ^ 8) * W.b_relation
  have id₁ : 2 * (X₁ + X₂) * (X₁ * X₂) + 2 * A * (X₁ + X₂) + 4 * B =
      (X₁ - X₂) ^ 2 * (X₃ + X₄) := by
    rw [w172908, w017075, w468001, w118079, w948971, w332491, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    linear_combination (-(36 ^ 3 / δ ^ 6)) * q₁
  have hsq : v ((X₁ - X₂) ^ 2) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ (v.nonneg _) w740289 two_ne_zero
  refine w204374 v w573381 A B (X₁ * X₂) (X₁ + X₂) hA hB hdisc ?_ ?_ ?_ ?_ ?_
  · rw [map_mul]; exact w908419 hX₁ (v.nonneg _) hX₂
  · exact (w573381 _ _).trans (max_le hX₁ hX₂)
  · rw [w741842, map_mul, map_mul]
    exact w907364 (v.nonneg _) hsq
      (w908419 hX₃ (v.nonneg _) w298278)
  · rw [id₁, map_mul]
    exact w907364 (v.nonneg _) hsq ((w573381 _ _).trans (max_le hX₃ w298278))
  · rw [id₂]; exact hsq

end w387988
