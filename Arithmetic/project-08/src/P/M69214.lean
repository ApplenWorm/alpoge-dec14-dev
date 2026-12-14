module
public import P.M94059
public import P.M98465

@[expose] public section

namespace w387988

open WeierstrassCurve Polynomial
open scoped Polynomial.Bivariate
open scoped Classical

section Sequence

variable {K : Type} [Field K]

private def w414374 {W : WeierstrassCurve K} (w : ℤ → K) (x : K) (P : W.toAffine.Point)
    (n : ℤ) : Prop :=
  (n • P = 0 ↔ w n = 0) ∧ (w n ≠ 0 → (n • P).xRep 0 = x - w (n + 1) * w (n - 1) / w n ^ 2)

private lemma w555393 {W : WeierstrassCurve K} {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xRep 0 +
        (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xRep 0 =
      (2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆) /
        (x₁ - x₂) ^ 2 := by
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx, Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero]
  have e₁ := h₁.1
  have e₂ := h₂.1
  rw [Affine.equation_iff] at e₁ e₂
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  rw [← add_div, div_left_inj' hd]
  simp only [b₂, b₄, b₆]
  linear_combination 2 * e₁ + 2 * e₂

private lemma w060815 {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Nonsingular x y) :
    (Affine.Point.some x y h).xRep 0 = x := by
  simp

private lemma w368496 {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (hβ : β ≠ 0) (w508098 : β ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
    (w247127 : w 1 = 1) (w187560 : w 2 = β) (w850106 : w 3 = γ)
    (w787602 : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (cons : ∀ m, w (m + 2) * w (m - 1) ^ 2 + w (m - 2) * w (m + 1) ^ 2 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) * w (m + 1) * w m * w (m - 1) - β ^ 2 * w m ^ 3)
    (n : ℤ) (hn : 2 ≤ n)
    (ih : ∀ j : ℤ, 0 ≤ j → j ≤ n → w414374 w x (Affine.Point.some x y h) j) :
    w414374 w x (Affine.Point.some x y h) (n + 1) := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := w060815 h
  have hsucc : ∀ m : ℤ, (m + 1) • P = m • P + P := fun m => by rw [add_zsmul, one_zsmul]
  have hpred : ∀ m : ℤ, (m - 1) • P = m • P - P := fun m => by
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg]
  have w322482 : (2 : ℤ) • P = P + P := two_zsmul P
  have c2 := ih 2 (by norm_num) hn
  have w717890 : P + P ≠ 0 := by
    rw [← w322482]
    exact fun h0 => hβ (by rw [← w187560]; exact c2.1.mp h0)
  have cn := ih n (by omega) le_rfl
  have w206821 := ih (n - 1) (by omega) (by omega)
  by_cases hA : (n - 1) • P = 0
  ·
    have w683593 : n • P = P := by
      rw [show n = n - 1 + 1 by ring, hsucc, hA, zero_add]
    have w656872 : w (n - 1) = 0 := w206821.1.mp hA
    have hn2 : n ≠ 2 := by
      rintro rfl
      have h1 : ((2 : ℤ) - 1) • P = P := by norm_num
      exact hP0 (h1 ▸ hA)
    have hn3 : n ≠ 3 := by
      rintro rfl
      norm_num at hA
      exact w717890 (by rw [← w322482]; exact hA)
    have w895170 := ih (n - 2) (by omega) (by omega)
    have w688658 := ih (n - 3) (by omega) (by omega)
    have hP2 : (n - 2) • P = -P := by
      rw [show n - 2 = n - 1 - 1 by ring, hpred, hA, zero_sub]
    have w169846 : (n - 3) • P = -(P + P) := by
      rw [show n - 3 = n - 1 - 2 by ring, sub_zsmul, hA, w322482, zero_add]
    have w503105 : w (n - 2) ≠ 0 := fun h0 => (neg_ne_zero.mpr hP0) (hP2 ▸ w895170.1.mpr h0)
    have w466624 : w (n - 3) ≠ 0 := fun h0 => (neg_ne_zero.mpr w717890) (w169846 ▸ w688658.1.mpr h0)
    have hwn : w n ≠ 0 := fun h0 => hP0 (w683593 ▸ cn.1.mpr h0)
    have s1 := w787602 (n - 1)
    rw [show n - 1 + 2 = n + 1 by ring, show n - 1 - 2 = n - 3 by ring,
      show n - 1 + 1 = n by ring, show n - 1 - 1 = n - 2 by ring, w656872] at s1
    have s2 := w787602 n
    rw [w656872] at s2
    have w456038 := cons (n - 2)
    rw [show n - 2 + 2 = n by ring, show n - 2 - 1 = n - 3 by ring,
      show n - 2 - 2 = n - 4 by ring, show n - 2 + 1 = n - 1 by ring, w656872] at w456038
    have w121965 : w (n + 1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at s1
      have : β ^ 2 * w n * w (n - 2) = 0 := by linear_combination -s1
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) hwn) w503105 this
    have w195795 : (n + 1) • P = P + P := by rw [hsucc, w683593]
    refine ⟨⟨fun h0 => absurd (w195795 ▸ h0) w717890, fun h0 => absurd h0 w121965⟩, fun _ => ?_⟩
    rw [w195795, ← w322482, c2.2 (by rw [w187560]; exact hβ), show (2 : ℤ) + 1 = 3 by norm_num,
      show (2 : ℤ) - 1 = 1 by norm_num, show n + 1 + 1 = n + 2 by ring,
      show n + 1 - 1 = n by ring, w247127, w187560, w850106]
    have e2 : w (n + 2) = -γ * w n ^ 2 / w (n - 2) := by
      field_simp
      linear_combination s2
    have e1 : w (n + 1) = β ^ 2 * w n * w (n - 2) / w (n - 3) := by
      field_simp
      linear_combination s1
    have e0 : w n = -β ^ 2 * w (n - 2) ^ 3 / w (n - 3) ^ 2 := by
      field_simp
      linear_combination w456038
    rw [e2, e1, e0]
    field_simp
  by_cases hB : n • P = 0
  ·
    have hwn : w n = 0 := cn.1.mp hB
    have hP1 : (n - 1) • P = -P := by rw [hpred, hB, zero_sub]
    have w656872 : w (n - 1) ≠ 0 := fun h0 => (neg_ne_zero.mpr hP0) (hP1 ▸ w206821.1.mpr h0)
    have k := cons (n - 1)
    rw [show n - 1 + 2 = n + 1 by ring, show n - 1 - 1 = n - 2 by ring,
      show n - 1 - 2 = n - 3 by ring, show n - 1 + 1 = n by ring, hwn] at k
    have w121965 : w (n + 1) ≠ 0 := by
      intro h0
      rw [h0] at k
      have : β ^ 2 * w (n - 1) ^ 3 = 0 := by linear_combination k
      exact mul_ne_zero (pow_ne_zero 2 hβ) (pow_ne_zero 3 w656872) this
    have w195795 : (n + 1) • P = P := by rw [hsucc, hB, zero_add]
    refine ⟨⟨fun h0 => absurd (w195795 ▸ h0) hP0, fun h0 => absurd h0 w121965⟩, fun _ => ?_⟩
    rw [w195795, hxP, show n + 1 - 1 = n by ring, hwn]
    simp
  ·
    have hwn : w n ≠ 0 := fun h0 => hB (cn.1.mpr h0)
    have w656872 : w (n - 1) ≠ 0 := fun h0 => hA (w206821.1.mpr h0)
    have xn1 := w206821.2 w656872
    rw [show n - 1 + 1 = n by ring, show n - 1 - 1 = n - 2 by ring] at xn1
    by_cases hC : (n + 1) • P = 0
    · have w683593 : n • P = -P := by
        rw [hsucc] at hC
        exact eq_neg_of_add_eq_zero_left hC
      have w106960 := cn.2 hwn
      rw [w683593, Affine.Point.xRep_neg, hxP] at w106960
      have w121965 : w (n + 1) = 0 := by
        have h0 : w (n + 1) * w (n - 1) / w n ^ 2 = 0 := by linear_combination w106960
        rcases div_eq_zero_iff.mp h0 with h0 | h0
        · exact (mul_eq_zero.mp h0).resolve_right w656872
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) hwn
      exact ⟨⟨fun _ => w121965, fun _ => hC⟩, fun h0 => absurd w121965 h0⟩
    · rcases hQ : n • P with _ | ⟨w106960, w040275, hn'⟩
      · exact absurd (by rw [hQ]; rfl) hB
      have w299728 := cn.2 hwn
      rw [hQ, w060815] at w299728
      have w288221 : w106960 ≠ x := by
        intro hx
        rcases (Affine.Point.X_eq_iff (h₁ := hn') (h₂ := h)).mp hx with h0 | h0
        · apply hA
          rw [hpred, hQ, h0, sub_self]
        · apply hC
          rw [hsucc, hQ, h0, neg_add_cancel]
      have w121965 : w (n + 1) ≠ 0 := by
        intro h0
        apply w288221
        rw [w299728, h0]
        simp
      refine ⟨⟨fun h0 => absurd h0 hC, fun h0 => absurd h0 w121965⟩, fun _ => ?_⟩
      have hsum := w555393 hn' h w288221
      rw [← hQ, ← hsucc, ← hpred, xn1] at hsum
      have w818866 := cons n
      have e : w (n - 2) = ((6 * x ^ 2 + W.b₂ * x + W.b₄) * w (n + 1) * w n * w (n - 1) -
          (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) * w n ^ 3 -
            w (n + 2) * w (n - 1) ^ 2) / w (n + 1) ^ 2 := by
        rw [← w508098]
        field_simp
        linear_combination w818866
      have hd : w106960 - x = -(w (n + 1) * w (n - 1)) / w n ^ 2 := by rw [w299728]; ring
      rw [show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by ring]
      rw [hd, w299728, e] at hsum
      rw [eq_sub_of_add_eq hsum]
      field_simp
      ring


private lemma w254540 {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (w499597 : β = 2 * y + W.a₁ * x + W.a₃) (hβ : β ≠ 0)
    (w508098 : β ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
    (hγ : γ = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈)
    (w579066 : w 0 = 0) (w247127 : w 1 = 1) (w187560 : w 2 = β) (w850106 : w 3 = γ) (w292230 : ∀ m, w (-m) = -w m)
    (w787602 : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (cons : ∀ m, w (m + 2) * w (m - 1) ^ 2 + w (m - 2) * w (m + 1) ^ 2 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) * w (m + 1) * w m * w (m - 1) - β ^ 2 * w m ^ 3)
    (n : ℤ) : w414374 w x (Affine.Point.some x y h) n := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := w060815 h
  have hy : y ≠ W.toAffine.negY x y := by
    intro e
    apply hβ
    rw [w499597]
    simp only [Affine.negY] at e
    linear_combination e
  have w257818 : w414374 w x P 2 := by
    have hq : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := w508098 ▸ pow_ne_zero 2 hβ
    have w717890 : (2 : ℤ) • P ≠ 0 := by
      rw [two_zsmul, Affine.Point.add_self_of_Y_ne hy]
      exact Affine.Point.some_ne_zero _
    refine ⟨⟨fun h0 => absurd h0 w717890,
      fun h0 => absurd (w187560 ▸ h0) hβ⟩, fun _ => ?_⟩
    rw [two_zsmul, Affine.Point.xRep_add_self_of_Y_ne h hy, show (2 : ℤ) + 1 = 3 by norm_num,
      show (2 : ℤ) - 1 = 1 by norm_num, w247127, w187560, w850106, w508098, hγ]
    simp only [Matrix.cons_val_zero]
    rw [show 4 * x ^ 3 + W.toAffine.b₂ * x ^ 2 + 2 * W.toAffine.b₄ * x + W.toAffine.b₆ =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ from rfl, mul_one, eq_sub_iff_add_eq,
      ← add_div, div_eq_iff hq]
    ring
  have nat : ∀ k : ℕ, w414374 w x P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => exact ⟨by simp [w579066], fun h0 => absurd w579066 h0⟩
      | 1, _ =>
        refine ⟨by simp [w247127, hP0], fun _ => ?_⟩
        simp [hxP, w579066]
      | 2, _ => exact w257818
      | k + 3, ih =>
        have := w368496 h w β γ hβ w508098 w247127 w187560 w850106 w787602 cons ((k + 2 : ℕ) : ℤ)
          (by push_cast; omega) (fun j hj0 hjk => by
            obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
            exact ih i (by omega))
        rw [show ((k + 3 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring]
        exact this
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact nat k
  · have c := nat k
    refine ⟨by rw [neg_zsmul, neg_eq_zero, w292230, neg_eq_zero]; exact c.1, fun hw => ?_⟩
    have hwk : w k ≠ 0 := fun h0 => hw (by rw [w292230, h0, neg_zero])
    rw [neg_zsmul, Affine.Point.xRep_neg, c.2 hwk, show -(k : ℤ) + 1 = -((k : ℤ) - 1) by ring,
      show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, w292230, w292230, w292230]
    ring

private lemma w419976 {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (w499597 : β = 2 * y + W.a₁ * x + W.a₃) (hβ : β = 0) (hγ : γ ≠ 0)
    (w247127 : w 1 = 1) (w850106 : w 3 = γ) (w292230 : ∀ m, w (-m) = -w m)
    (w135571 : ∀ m, Even m → w m = 0)
    (w787602 : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (n : ℤ) : w414374 w x (Affine.Point.some x y h) n := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := w060815 h
  have hy : y = W.toAffine.negY x y := by
    simp only [Affine.negY]
    linear_combination w499597.symm.trans hβ
  have w717890 : P + P = 0 := Affine.Point.add_self_of_Y_eq hy
  have w771206 : ∀ k : ℕ, w (2 * k + 1) ≠ 0 ∧ w (2 * k + 3) ≠ 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simp [w247127], by simp [w850106, hγ]⟩
    | succ k ih =>
      refine ⟨by rw [show 2 * ((k + 1 : ℕ) : ℤ) + 1 = 2 * k + 3 by push_cast; ring]; exact ih.2,
        ?_⟩
      have s := w787602 (2 * k + 3)
      rw [show (2 * k + 3 : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) + 3 by push_cast; ring,
        show (2 * k + 3 : ℤ) - 2 = 2 * k + 1 by ring, hβ] at s
      intro h0
      rw [h0, zero_mul] at s
      have : γ * w (2 * k + 3) ^ 2 = 0 := by linear_combination s
      exact mul_ne_zero hγ (pow_ne_zero 2 ih.2) this
  have hodd : ∀ m : ℤ, ¬ Even m → w m ≠ 0 := by
    intro m hm
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hm
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · exact (w771206 k).1
    · rcases k with _ | k
      · simpa using (w771206 0).1
      · have e : 2 * -((k + 1 : ℕ) : ℤ) + 1 = -(2 * k + 1) := by push_cast; ring
        rw [e, w292230, neg_ne_zero]
        exact (w771206 k).1
  have w484628 : ∀ m : ℤ, m • P = 0 ↔ Even m := by
    intro m
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
    · simp only [even_two_mul, iff_true]
      rw [two_mul, add_zsmul, ← zsmul_add, w717890, zsmul_zero]
    · simp only [Int.not_even_two_mul_add_one, iff_false]
      rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, w717890, zsmul_zero, zero_add, one_zsmul]
      exact hP0
  refine ⟨(w484628 n).trans ⟨w135571 n, fun h0 => by_contra fun hn => hodd n hn h0⟩, fun hw => ?_⟩
  have hn : ¬ Even n := fun he => hw (w135571 n he)
  have w683593 : n • P = P := by
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hn
    rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, w717890, zsmul_zero, zero_add, one_zsmul]
  have hw1 : w (n + 1) = 0 := w135571 _ (by
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hn
    exact ⟨j + 1, by ring⟩)
  rw [w683593, hxP, hw1]
  ring

end Sequence

section w495147

private lemma w470382 (n : ℕ) : normEDS (2 : ℤ) 3 2 n = n := by
  induction n using normEDSRec with
  | zero => simp
  | one => simp
  | two => simp
  | three => simp
  | four => norm_num [normEDS_four]
  | even m h1 h2 h3 h4 h5 =>
    have e := normEDS_even (b := (2 : ℤ)) (c := 3) (d := 2) ((m : ℤ) + 3)
    push_cast at h1 h2 h3 h4 h5 ⊢
    rw [show (m : ℤ) + 3 - 1 = m + 2 by ring, show (m : ℤ) + 3 + 2 = m + 5 by ring,
      show (m : ℤ) + 3 - 2 = m + 1 by ring, show (m : ℤ) + 3 + 1 = m + 4 by ring,
      h1, h2, h3, h4, h5] at e
    refine mul_right_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
    rw [e]
    ring
  | odd m h1 h2 h3 h4 =>
    have e := normEDS_odd (b := (2 : ℤ)) (c := 3) (d := 2) ((m : ℤ) + 2)
    push_cast at h1 h2 h3 h4 ⊢
    rw [show (m : ℤ) + 2 + 2 = m + 4 by ring, show (m : ℤ) + 2 - 1 = m + 1 by ring,
      show (m : ℤ) + 2 + 1 = m + 3 by ring, h1, h2, h3, h4] at e
    rw [e]
    ring

private noncomputable abbrev w650473 : ℤ → MvPolynomial (Fin 3) ℤ :=
  normEDS (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 4)

private lemma w217350 {n : ℤ} (hn : n ≠ 0) : w650473 n ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval ![(2 : ℤ), 3, 6]) h0
  rw [map_normEDS] at h1
  norm_num at h1
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [w470382] at h1
    exact hn (by exact_mod_cast h1)
  · rw [normEDS_neg, w470382, neg_eq_zero] at h1
    exact hn (by rw [neg_eq_zero]; exact_mod_cast h1)

private def w264147 {R : Type} [CommRing R] (w : ℤ → R) (b k : R) (n : ℤ) : Prop :=
  w (n + 2) * w (n - 1) ^ 2 + w (n - 2) * w (n + 1) ^ 2 =
    k * w (n + 1) * w n * w (n - 1) - b ^ 2 * w n ^ 3

private lemma w186244
    (hS : ∀ (R : Type) [CommRing R] (b c d : R) (m : ℤ),
      normEDS b c d (m + 2) * normEDS b c d (m - 2) =
        b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2)
    (n : ℤ) : w264147 w650473 (MvPolynomial.X 0) (MvPolynomial.X 2) n := by
  have w787602 := hS (MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 4)
  have step : ∀ N : ℤ, w650473 (N - 1) ≠ 0 →
      w264147 w650473 (MvPolynomial.X 0) (MvPolynomial.X 2) N →
      w264147 w650473 (MvPolynomial.X 0) (MvPolynomial.X 2) (N + 1) := by
    intro N hN hs
    unfold w264147 at hs ⊢
    apply mul_left_cancel₀ hN
    have w926895 := w787602 (N + 1)
    have w465394 := w787602 N
    rw [show N + 1 + 2 = N + 3 by ring, show N + 1 - 2 = N - 1 by ring,
      show N + 1 + 1 = N + 2 by ring, show N + 1 - 1 = N by ring] at w926895 ⊢
    linear_combination w650473 N ^ 2 * w926895 + w650473 (N + 2) * hs -
      w650473 (N + 1) ^ 2 * w465394
  have nat : ∀ k : ℕ, w264147 w650473 (MvPolynomial.X 0) (MvPolynomial.X 2) k := by
    intro k
    induction k with
    | zero =>
      unfold w264147
      simp [normEDS_neg]
    | succ k ih =>
      rcases k with _ | k
      · unfold w264147
        norm_num [normEDS_neg]
      rcases k with _ | k
      · unfold w264147
        norm_num [normEDS_four]
        ring
      have := step ((k + 2 : ℕ) : ℤ) (w217350 (by push_cast; omega)) ih
      rw [show ((k + 2 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring]
      exact this
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact nat k
  · have s := nat k
    unfold w264147 at s ⊢
    rw [show -(k : ℤ) + 2 = -((k : ℤ) - 2) by ring, show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring,
      show -(k : ℤ) - 2 = -((k : ℤ) + 2) by ring, show -(k : ℤ) + 1 = -((k : ℤ) - 1) by ring]
    simp only [normEDS_neg]
    linear_combination -s

private lemma w300754
    (hS : ∀ (R : Type) [CommRing R] (b c d : R) (m : ℤ),
      normEDS b c d (m + 2) * normEDS b c d (m - 2) =
        b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2)
    {R : Type} [CommRing R] (b c k : R) (n : ℤ) :
    w264147 (normEDS b c (c * k - b ^ 4)) b k n := by
  have s := congrArg (MvPolynomial.aeval (R := ℤ) ![b, c, k]) (w186244 hS n)
  simp only [map_add, map_sub, map_mul, map_pow, map_normEDS, MvPolynomial.aeval_X] at s
  simpa [w264147] using s

end w495147


section w569116

variable {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K)

private noncomputable def w885884 (n : ℤ) : K :=
  normEDS (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n

private lemma w204660 (n : ℤ) : (W.ψ n).evalEval x y = w885884 W x y n := by
  have := map_normEDS (b := W.ψ₂) (c := C W.Ψ₃) (d := C W.preΨ₄)
    (f := (evalRingHom x).comp (evalRingHom (C y))) n
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, eval_C] at this
  rw [w885884, ← Affine.evalEval_polynomialY]
  exact this

private lemma w078465 {f g : K[X][Y]}
    (hfg : AdjoinRoot.mk W.toAffine.polynomial f = AdjoinRoot.mk W.toAffine.polynomial g)
    (he : W.toAffine.Equation x y) : f.evalEval x y = g.evalEval x y := by
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_mk.mp hfg
  have h0 : W.toAffine.polynomial.evalEval x y = 0 := he
  rw [← sub_eq_zero, ← evalEval_sub, hc, evalEval_mul, h0, zero_mul]

private lemma w606929 (he : W.toAffine.Equation x y) (n : ℤ) :
    (W.ΨSq n).eval x = w885884 W x y n ^ 2 := by
  have h1 := Affine.CoordinateRing.mk_Ψ_sq W n
  rw [← Affine.CoordinateRing.mk_ψ, ← map_pow] at h1
  have h2 := w078465 W x y h1 he
  rw [evalEval_pow, evalEval_C, w204660] at h2
  exact h2.symm

private lemma w400404 (he : W.toAffine.Equation x y) (n : ℤ) :
    (W.Φ n).eval x = x * w885884 W x y n ^ 2 -
      w885884 W x y (n + 1) * w885884 W x y (n - 1) := by
  have h1 := w078465 W x y (Affine.CoordinateRing.mk_φ W n) he
  rw [evalEval_C, WeierstrassCurve.φ, evalEval_sub, evalEval_mul, evalEval_mul, evalEval_pow,
    evalEval_C, eval_X, w204660, w204660, w204660] at h1
  exact h1.symm

private lemma w327805 (he : W.toAffine.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  rw [Affine.equation_iff] at he
  simp only [b₂, b₄, b₆]
  linear_combination 4 * he

private lemma w384532 :
    W.Ψ₃.eval x = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  simp only [Ψ₃, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat]

private lemma w674150 (he : W.toAffine.Equation x y) :
    W.preΨ₄.eval x = W.Ψ₃.eval x * (6 * x ^ 2 + W.b₂ * x + W.b₄) -
      (2 * y + W.a₁ * x + W.a₃) ^ 4 := by
  have h4 : (2 * y + W.a₁ * x + W.a₃) ^ 4 =
      (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) ^ 2 := by
    rw [← w327805 W x y he]
    ring
  rw [h4, w384532]
  simp only [preΨ₄, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat, b₂, b₄, b₆,
    b₈]
  ring

private lemma w130200 (h : W.toAffine.Nonsingular x y)
    (hβ : 2 * y + W.a₁ * x + W.a₃ = 0) : W.Ψ₃.eval x ≠ 0 := by
  rw [Affine.nonsingular_iff] at h
  obtain ⟨he, hn⟩ := h
  rw [Affine.equation_iff] at he
  have hX : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rcases hn with hn | hn
    · exact hn
    · exact absurd (by linear_combination hβ) hn
  have key : W.Ψ₃.eval x = -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 := by
    rw [w384532]
    simp only [b₂, b₄, b₆, b₈]
    linear_combination ((W.a₁ ^ 2 + 2 * W.a₂) * y - W.a₁ * W.a₂ * x - W.a₁ * W.a₄ +
      W.a₂ * W.a₃ + 3 * W.a₃ * x + 6 * x * y) * hβ + (-W.a₁ ^ 2 - 4 * W.a₂ - 12 * x) * he
  rw [key, neg_ne_zero]
  exact pow_ne_zero 2 (sub_ne_zero.mpr hX)

end w569116

private lemma w652756 (hW : w404464) {R : Type} [CommRing R]
    (b c d : R) (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2 := by
  have h := hW R b c d m 2 1
  simp only [IsEllipticNet.rel, add_zero, show (2 : ℤ) + 1 = 3 by norm_num,
    show (2 : ℤ) - 1 = 1 by norm_num, normEDS_one, normEDS_two, normEDS_three] at h
  linear_combination h

public theorem w490733 : w451762 := by
  intro hW K _ W x y h n
  have hS := fun (R : Type) [CommRing R] (b c d : R) (m : ℤ) => w652756 hW b c d m
  have he := h.1
  have hδ := w674150 W x y he
  have w329498 : ∀ m, w885884 W x y m = normEDS (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x)
      (W.Ψ₃.eval x * (6 * x ^ 2 + W.b₂ * x + W.b₄) - (2 * y + W.a₁ * x + W.a₃) ^ 4) m := by
    intro m
    rw [w885884, hδ]
  have w787602 : ∀ m, w885884 W x y (m + 2) * w885884 W x y (m - 2) =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 * w885884 W x y (m + 1) * w885884 W x y (m - 1) -
        W.Ψ₃.eval x * w885884 W x y m ^ 2 := fun m => hS K _ _ _ m
  have cons : ∀ m, w885884 W x y (m + 2) * w885884 W x y (m - 1) ^ 2 +
      w885884 W x y (m - 2) * w885884 W x y (m + 1) ^ 2 =
        (6 * x ^ 2 + W.b₂ * x + W.b₄) * w885884 W x y (m + 1) * w885884 W x y m *
          w885884 W x y (m - 1) - (2 * y + W.a₁ * x + W.a₃) ^ 2 * w885884 W x y m ^ 3 := by
    intro m
    simp only [w329498]
    exact w300754 hS _ _ _ m
  have w292230 : ∀ m, w885884 W x y (-m) = -w885884 W x y m := fun m => normEDS_neg ..
  have w247127 : w885884 W x y 1 = 1 := normEDS_one ..
  have w850106 : w885884 W x y 3 = W.Ψ₃.eval x := normEDS_three ..
  have w920414 : w414374 (w885884 W x y) x (Affine.Point.some x y h) n := by
    by_cases hβ : 2 * y + W.a₁ * x + W.a₃ = 0
    · refine w419976 h _ _ _ rfl hβ (w130200 W x y h hβ) w247127 w850106 w292230
        (fun m hm => ?_) w787602 n
      simp [w885884, normEDS, hm, hβ]
    · exact w254540 h _ _ _ rfl hβ (w327805 W x y he) (w384532 W x)
        (normEDS_zero ..) w247127 (normEDS_two ..) w850106 w292230 w787602 cons n
  have hΨ := w606929 W x y he n
  have hΦ := w400404 W x y he n
  refine ⟨by rw [hΨ, pow_eq_zero_iff two_ne_zero]; exact w920414.1, fun w713276 => ?_⟩
  have hwn : w885884 W x y n ≠ 0 := fun h0 => w713276 (by rw [hΨ, h0]; ring)
  rw [w920414.2 hwn, hΦ, hΨ]
  field_simp

public theorem w932888 : w328730 :=
  w490733 w069674

end w387988
