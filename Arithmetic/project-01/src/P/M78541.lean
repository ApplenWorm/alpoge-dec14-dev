import Mathlib
import P.M68118
import P.M90283
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w442172

open w733392.w556726 w733392.w556726.A Complex

lemma w177957 (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.sin w‖ = ‖(cexp (-w * I) - cexp (w * I)) * I‖ := by rw [Complex.two_sin]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_sub_le (cexp (-w * I)) (cexp (w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma w621296 (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.cos w‖ = ‖cexp (w * I) + cexp (-w * I)‖ := by rw [Complex.two_cos]
  rw [norm_mul] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_add_le (cexp (w * I)) (cexp (-w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma w976066 (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * I)) = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith [h1, h2]

lemma w154499 (w : ℂ) (hw : |w.re| ≤ 1 / 2) :
    2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have w683248 : (Real.pi : ℂ) * w = ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq := w976066 (Real.pi * w.re) (Real.pi * w.im)
  rw [← w683248] at hsq
  have hpi := Real.pi_pos
  have w473022 : 3 < Real.pi := Real.pi_gt_three
  have hs : 2 * |w.re| ≤ |Real.sin (Real.pi * w.re)| := by
    have h0 : 0 ≤ Real.pi * |w.re| := by positivity
    have h1 : Real.pi * |w.re| ≤ Real.pi / 2 := by nlinarith [abs_nonneg w.re]
    have := Real.mul_le_sin h0 h1
    have e : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |w.re|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
      rcases abs_cases w.re with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hnn ⊢; exact abs_of_nonneg hnn
      · have hx : w.re = -|w.re| := by linarith
        conv_lhs => rw [hx]
        rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    rw [e]
    calc 2 * |w.re| = 2 / Real.pi * (Real.pi * |w.re|) := by field_simp
      _ ≤ _ := this
  have w800729 : 2 * |w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
    have : |Real.pi * w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
      rcases le_total 0 (Real.pi * w.im) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        exact Real.self_le_sinh_iff.mpr h
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
        rw [Real.sinh_neg] at this
        linarith
    rw [abs_mul, abs_of_pos hpi] at this
    nlinarith [abs_nonneg w.im]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [Complex.sq_norm, hsq]
  have w087246 : (2 * |w.re|) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hs 2
  have w105579 : (2 * |w.im|) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) w800729 2
  have : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 := by
    rw [hn2, mul_pow, hn]
    have := sq_abs w.re; have := sq_abs w.im
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this

lemma w069155 (w : ℂ) (δ : ℝ) (h : ∀ n : ℤ, δ ≤ ‖w - n‖) :
    2 * δ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set m := round w.re
  have hr : |(w - m).re| ≤ 1 / 2 := by simpa using abs_sub_round w.re
  have h1 := w154499 (w - m) hr
  have e : Complex.sin ((Real.pi : ℂ) * (w - m)) =
      Complex.sin ((Real.pi : ℂ) * w) * Complex.cos ((m : ℂ) * Real.pi) := by
    rw [mul_sub, Complex.sin_sub, mul_comm (Real.pi : ℂ) (m : ℂ), Complex.sin_int_mul_pi]; ring
  have hc : ‖Complex.cos ((m : ℂ) * Real.pi)‖ = 1 := by
    have := Complex.sin_sq_add_cos_sq ((m : ℂ) * Real.pi)
    rw [Complex.sin_int_mul_pi] at this
    have h2 : Complex.cos ((m : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
    have := congrArg norm h2
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  rw [e, norm_mul, hc, mul_one] at h1
  linarith [h m]

lemma w835577 (u : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) :
    ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.pi * Real.exp (Real.pi * R) * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) (s := Metric.closedBall (0 : ℂ) R)
    (x := 0) (y := u) (C := Real.pi * Real.exp (Real.pi * R))
    (fun x _ => by fun_prop)
    (fun x hx => by
      have hd : deriv (fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) x =
          Complex.cos ((Real.pi : ℂ) * x) * Real.pi := by
        have := ((hasDerivAt_id x).const_mul (Real.pi : ℂ)).csin
        simp only [id, mul_one] at this
        exact this.deriv
      rw [hd, norm_mul]
      have hx' : ‖x‖ ≤ R := by simpa using hx
      have h1 := w621296 ((Real.pi : ℂ) * x)
      have h2 : |((Real.pi : ℂ) * x).im| ≤ Real.pi * R := by
        have : ((Real.pi : ℂ) * x).im = Real.pi * x.im := by simp
        rw [this, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm x).trans hx') Real.pi_pos.le
      have h3 := h1.trans (Real.exp_le_exp.mpr h2)
      have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      nlinarith [Real.pi_pos, norm_nonneg (Complex.cos ((Real.pi : ℂ) * x))])
    (convex_closedBall 0 R) (by simp [hR]) (by simpa using hu)
  simpa using key

section w257410

variable (L : PeriodPair)

lemma w783217 (hL : v354052 L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

lemma w230410 (hL : v354052 L) : 1 / 2 ≤ (L.ω₂ / L.ω₁).im := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have : τ.re * τ.re ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith

lemma w675786 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by
  have key : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
      subst ha; simp; exact Int.one_le_abs hb |>.trans (by nlinarith [abs_nonneg b, sq_abs b])
    rcases eq_or_ne b 0 with hb | hb
    · subst hb; simp; nlinarith [Int.one_le_abs ha, sq_abs a, abs_nonneg a]
    have h1 := Int.one_le_abs ha
    have h2 := Int.one_le_abs hb
    rw [abs_mul, ← sq_abs a, ← sq_abs b]
    nlinarith
  exact_mod_cast key

lemma w119964 (hL : v354052 L) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ ‖(a : ℂ) + b * (L.ω₂ / L.ω₁)‖ := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have hr : |2 * (a * b * τ.re)| ≤ |(a : ℝ) * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg ((a : ℝ) * b)]
  have hq : ‖(a : ℂ) + b * τ‖ ^ 2 = (a + b * τ.re) ^ 2 + (b * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi := w675786 a b h
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (τ.re * τ.re + τ.im * τ.im) := by nlinarith [sq_nonneg (b : ℝ)]
  have : 1 ≤ ‖(a : ℂ) + b * τ‖ ^ 2 := by
    rw [hq]; nlinarith [neg_abs_le (2 * (a * b * τ.re))]
  nlinarith [norm_nonneg ((a : ℂ) + b * τ)]

def w767388 (ℓ : ℝ) (σ : ℂ) : Prop :=
  1 / (2 * ℓ) ≤ |σ.im| ∧ ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 / ℓ ≤ ‖(a : ℂ) + b * σ‖

lemma w542578 (hL : v354052 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : w767388 ℓ (L.ω₂ / L.ω₁) := by
  have hi := w230410 L hL
  refine ⟨?_, fun a b h => ?_⟩
  · rw [abs_of_pos (by linarith)]
    calc 1 / (2 * ℓ) ≤ 1 / 2 := by gcongr; linarith
      _ ≤ _ := hi
  · calc 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; exact hℓ
      _ ≤ _ := w119964 L hL a b h

lemma w968158 (hL : v354052 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hτ : ‖L.ω₂ / L.ω₁‖ ≤ ℓ) :
    w767388 ℓ (L.ω₁ / L.ω₂) := by
  obtain ⟨n1, w570428⟩ := w783217 L hL
  have hi := w230410 L hL
  set τ := L.ω₂ / L.ω₁ with w357142
  have w551961 : τ ≠ 0 := div_ne_zero w570428 n1
  have hinv : L.ω₁ / L.ω₂ = τ⁻¹ := by rw [w357142, inv_div]
  rw [hinv]
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr w551961
  have w795422 : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.mp hL.2.1; nlinarith
  have w588651 : τ.im ≤ ℓ := (Complex.im_le_norm τ).trans hτ
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hns,
      le_div_iff₀ hns, Complex.normSq_apply]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  · have e : (a : ℂ) + b * τ⁻¹ = ((b : ℂ) + a * τ) / τ := by field_simp; ring
    rw [e, norm_div]
    have hm := w119964 L hL b a h.symm
    have w546120 : 0 < ‖τ‖ := norm_pos_iff.mpr w551961
    rw [div_le_div_iff₀ (by linarith) w546120]
    nlinarith

lemma w696561 (h1 : L.ω₁ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₁ * (a + b * (L.ω₂ / L.ω₁)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩

lemma w294948 (h2 : L.ω₂ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₂ * (a + b * (L.ω₁ / L.ω₂)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩

end w257410

section Blocks

variable {l : ℂ} (Λ : v885827 l)

lemma w052388 (i : Fin 4) :
    Λ.w722624 i ≠ 0 ∧
    (∀ z, z ∈ (Λ.w683382 i).lattice ↔ ∃ a b : ℤ, z = Λ.w722624 i * (a + b * w222087 Λ i)) ∧
    ‖(Λ.w683382 i).ω₁‖ ≤ ‖Λ.w722624 i‖ ∧ v354052 (Λ.w683382 i) := by
  have r1 := Λ.w950841
  have r2 := Λ.w244363
  obtain ⟨a1, a2⟩ := w783217 _ r1
  obtain ⟨w747348, w583709⟩ := w783217 _ r2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := r1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have w066881 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := r2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr w747348), one_mul] at this; exact this
  fin_cases i <;> simp only [v885827.w722624, v885827.w683382, w222087] <;> norm_num
  · exact ⟨a1, w696561 _ a1, r1⟩
  · exact ⟨a2, w294948 _ a2, m1, r1⟩
  · exact ⟨w747348, w696561 _ w747348, r2⟩
  · exact ⟨w583709, w294948 _ w583709, w066881, r2⟩

lemma w096066 (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (h1 : ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ)
    (h2 : ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ) (i : Fin 4) : w767388 ℓ (w222087 Λ i) := by
  fin_cases i <;> simp only [w222087] <;> norm_num
  · exact w542578 _ Λ.w950841 ℓ hℓ
  · exact w968158 _ Λ.w950841 ℓ hℓ h1
  · exact w542578 _ Λ.w244363 ℓ hℓ
  · exact w968158 _ Λ.w244363 ℓ hℓ h2

lemma w091070 (i : Fin 4) : (w222087 Λ i).im ≠ 0 := by
  have := w096066 Λ (max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) i
  have h := this.1
  intro h0
  rw [h0, abs_zero] at h
  have : 0 < 1 / (2 * max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) := by positivity
  linarith

end Blocks

section Factors

variable {l : ℂ} (Λ : v885827 l)

lemma w838887 (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

lemma w685228 (ℓ : ℕ) (i : Fin 4) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i)) :
    |(k : ℝ) * (w222087 Λ i).im| ≤ A.w545725 ℓ + 2 := by
  have hI : 0 < |(w222087 Λ i).im| := abs_pos.mpr (w091070 Λ i)
  have hY : 0 ≤ A.w545725 ℓ + 2 := by unfold A.w545725; positivity
  have hK : ((A.w176945 Λ ℓ i : ℕ) : ℝ) ≤ (A.w545725 ℓ + 2) / |(w222087 Λ i).im| := Nat.floor_le (by positivity)
  have hk' : |(k : ℝ)| ≤ (A.w176945 Λ ℓ i : ℝ) := by
    rw [Finset.mem_Icc] at hk
    rw [abs_le]; constructor <;> [have := hk.1; have := hk.2] <;> exact_mod_cast (by omega)
  rw [abs_mul]
  calc |(k : ℝ)| * |(w222087 Λ i).im| ≤ (A.w545725 ℓ + 2) / |(w222087 Λ i).im| * |(w222087 Λ i).im| := by
        gcongr; exact hk'.trans hK
    _ = A.w545725 ℓ + 2 := by field_simp

lemma w379570 (ℓ : ℕ) (i : Fin 4) (b : ℤ) (h : |(b : ℝ) * (w222087 Λ i).im| < A.w545725 ℓ + 2) :
    b ∈ Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i) := by
  have hI : 0 < |(w222087 Λ i).im| := abs_pos.mpr (w091070 Λ i)
  rw [abs_mul, ← lt_div_iff₀ hI] at h
  have h1 : b.natAbs ≤ A.w176945 Λ ℓ i := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le
  rw [Finset.mem_Icc]; constructor <;> omega

lemma v708517 (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (i : Fin 4) (hg : w767388 ℓ (w222087 Λ i)) :
    (2 * A.w176945 Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * A.w545725 ℓ := by
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hI : 0 < |(w222087 Λ i).im| := abs_pos.mpr (w091070 Λ i)
  have hY : 0 ≤ A.w545725 ℓ + 2 := by unfold A.w545725; positivity
  have hK : ((A.w176945 Λ ℓ i : ℕ) : ℝ) ≤ (A.w545725 ℓ + 2) / |(w222087 Λ i).im| := Nat.floor_le (by positivity)
  have h2 : (A.w545725 ℓ + 2) / |(w222087 Λ i).im| ≤ (A.w545725 ℓ + 2) * (2 * ℓ) := by
    rw [div_le_iff₀ hI]
    have := hg.1
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have w582481 : 9 ≤ A.w545725 ℓ := by
    unfold A.w545725; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  nlinarith

lemma w830328 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    w312367 Λ ℓ i (ζ + 1) = (-1) ^ (Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i)).card * w312367 Λ ℓ i ζ := by
  unfold w312367
  rw [← Finset.prod_neg]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (Real.pi : ℂ) * (ζ + 1 - k * w222087 Λ i) = (Real.pi : ℂ) * (ζ - k * w222087 Λ i) + Real.pi by ring,
    Complex.sin_add_pi]

lemma w919932 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    w312367 Λ ℓ i (ζ + 1) ^ 2 = w312367 Λ ℓ i ζ ^ 2 := by
  rw [w830328, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

lemma w656374 (i : Fin 4) : Λ.w722624 i ∈ (Λ.w683382 i).lattice :=
  ((w052388 Λ i).2.1 _).mpr ⟨1, 0, by simp⟩

lemma w088398 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : w715144 Λ ℓ i (ζ + 1) = w715144 Λ ℓ i ζ := by
  have w573381 := w656374 Λ i
  have e : Λ.w722624 i * (ζ + 1) = Λ.w722624 i * ζ + Λ.w722624 i := by ring
  have hiff : Λ.w722624 i * (ζ + 1) ∈ (Λ.w683382 i).lattice ↔ Λ.w722624 i * ζ ∈ (Λ.w683382 i).lattice := by
    rw [e]; exact ⟨fun h => by simpa using Submodule.sub_mem _ h w573381, fun h => Submodule.add_mem _ h w573381⟩
  unfold w715144
  by_cases h : Λ.w722624 i * ζ ∈ (Λ.w683382 i).lattice
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hf : (fun z => w312367 Λ ℓ i (z + 1)) =
        fun z => (-1 : ℂ) ^ (Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i)).card * w312367 Λ ℓ i z :=
      funext fun z => w830328 Λ ℓ i z
    have hd := congrArg (fun g => deriv g ζ) hf
    simp only [deriv_comp_add_const, deriv_const_mul_field'] at hd
    rw [hd, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, w919932]
    unfold v885827.v617636
    rw [e, PeriodPair.weierstrassP_add_coe (Λ.w683382 i) (Λ.w722624 i * ζ) ⟨_, w573381⟩]

end Factors

end w733392.w556726.w442172

namespace w733392.w556726

open w733392.w556726.A w733392.w556726.w442172

theorem w010158 : w733392.w556726.A.w193129 := fun l Λ ℓ i ζ =>
  ⟨w919932 Λ ℓ i ζ, w088398 Λ ℓ i ζ⟩

theorem w442172.w929621 (h2f : w733392.w556726.A.w240517) : w733392.w556726.A.w389244 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.w006114
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := w096066 Λ ℓ (by linarith) t1 t2 i
  exact ⟨hg.1, v708517 Λ ℓ H.w006114 i hg⟩

theorem w442172.w769923 (h2f : w733392.w556726.A.w240517) : w733392.w556726.A.w467504 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i ζ hζ
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.w006114
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := w096066 Λ ℓ (by linarith) t1 t2 i
  have hc := v708517 Λ ℓ H.w006114 i hg
  have w308160 : (0 : ℝ) < ℓ := by linarith
  have hf : ∀ k ∈ Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i),
      1 / (4 * (ℓ : ℝ)) ≤ ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * w222087 Λ i))‖ := by
    intro k _
    have h2 := w069155 (ζ - k * w222087 Λ i) (1 / (4 * ℓ)) (fun n => by
      have hm := hg.2 (1 - 2 * n) (-2 * k) (Or.inl (by omega))
      have e : ((1 - 2 * n : ℤ) : ℂ) + ((-2 * k : ℤ) : ℂ) * w222087 Λ i =
          2 * (1 / 2 - (n + k * w222087 Λ i)) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_two] at hm
      have t := norm_sub_le (ζ - k * w222087 Λ i - n) (ζ - 1 / 2)
      have e2 : (ζ - k * w222087 Λ i - n) - (ζ - 1 / 2) = 1 / 2 - ((n : ℂ) + k * w222087 Λ i) := by ring
      rw [e2] at t
      have : 1 / (4 * (ℓ : ℝ)) = 1 / (2 * ℓ) - 1 / (4 * ℓ) := by field_simp; norm_num
      have : 1 / (2 * (ℓ : ℝ)) = 1 / ℓ / 2 := by field_simp
      linarith)
    have : 1 / (4 * (ℓ : ℝ)) ≤ 2 * (1 / (4 * ℓ)) := by
      have : 0 ≤ 1 / (4 * (ℓ : ℝ)) := by positivity
      linarith
    linarith
  unfold w312367
  rw [norm_prod]
  have hp : (1 / (4 * (ℓ : ℝ))) ^ (Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i)).card ≤
      ∏ k ∈ Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i),
        ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * w222087 Λ i))‖ := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hf
  rw [w838887] at hp
  refine le_trans ?_ hp
  rw [Real.rpow_neg (by positivity), one_div, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact_mod_cast hc

end w733392.w556726

namespace w733392.w556726.w442172

open w733392.w556726 w733392.w556726.A

lemma w343305 {l : ℂ} (Λ : v885827 l) (z : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (Λ.v034202 z) (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F)) =
      ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) * ∏ i, Λ.v617636 i (z i) ^ (m i) := by
  rw [w843103, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1

end w733392.w556726.w442172

namespace w733392.w556726

open w733392.w556726.A w733392.w556726.w442172

theorem w523835 : w733392.w556726.A.w266832 := by
  intro l Λ ℓ F t s w795580 w937357
  rw [w343305, Finset.mul_sum, w825127]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : m i ≤ w733392.w556726.w407988 ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (w795580 i).le
  rw [w715144, if_neg (w937357 i), mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

end w733392.w556726

namespace w733392.w556726.w442172

open w733392.w556726 w733392.w556726.A Filter Topology

section w577132

variable {l : ℂ} (Λ : v885827 l) (ℓ : ℕ) (i : Fin 4)

lemma w872716 : Differentiable ℂ (w312367 Λ ℓ i) := by
  unfold w312367; fun_prop

lemma w446762 (w065344 : ℂ) (h : Λ.w722624 i * w065344 ∈ (Λ.w683382 i).lattice) (hI : |w065344.im| < A.w545725 ℓ + 2) :
    w312367 Λ ℓ i w065344 = 0 := by
  obtain ⟨a, b, hab⟩ := ((w052388 Λ i).2.1 _).mp h
  have hz : w065344 = a + b * w222087 Λ i := mul_left_cancel₀ (w052388 Λ i).1 hab
  have hb := w379570 Λ ℓ i b (by rw [hz] at hI; simpa using hI)
  unfold w312367
  apply Finset.prod_eq_zero hb
  rw [hz, show (Real.pi : ℂ) * (a + b * w222087 Λ i - b * w222087 Λ i) = a * Real.pi by ring]
  exact Complex.sin_int_mul_pi a

lemma w528879 (w065344 : ℂ) : ∀ᶠ ζ in 𝓝 w065344,
    Λ.w722624 i * ζ ∉ ((Λ.w683382 i).lattice : Set ℂ) \ {Λ.w722624 i * w065344} :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((Λ.w683382 i).compl_lattice_sdiff_singleton_mem_nhds (Λ.w722624 i * w065344))

lemma w485640 (w065344 : ℂ) (hI : |w065344.im| < A.w545725 ℓ + 2) : DifferentiableAt ℂ (w715144 Λ ℓ i) w065344 := by
  have hϖ := (w052388 Λ i).1
  by_cases h : Λ.w722624 i * w065344 ∈ (Λ.w683382 i).lattice
  · have hS0 := w446762 Λ ℓ i w065344 h hI
    have heq : w715144 Λ ℓ i =ᶠ[𝓝 w065344] fun ζ => (dslope (w312367 Λ ℓ i) w065344 ζ) ^ 2 / Λ.w722624 i ^ 2 *
        ((Λ.w722624 i * ζ - Λ.w722624 i * w065344) ^ 2 *
          PeriodPair.weierstrassPExcept (Λ.w683382 i) (Λ.w722624 i * w065344) (Λ.w722624 i * ζ) + 1 -
          (Λ.w722624 i * ζ - Λ.w722624 i * w065344) ^ 2 / (Λ.w722624 i * w065344) ^ 2) -
        w312367 Λ ℓ i ζ ^ 2 * (w733392.v150566 l / 3) := by
      filter_upwards [w528879 Λ i w065344] with ζ hζ
      by_cases hz : ζ = w065344
      · subst hz
        rw [w715144, if_pos h, dslope_same, hS0]
        simp
      · have w713276 : Λ.w722624 i * ζ ≠ Λ.w722624 i * w065344 := fun he => hz (mul_left_cancel₀ hϖ he)
        have hn : Λ.w722624 i * ζ ∉ (Λ.w683382 i).lattice := fun hm => hζ ⟨hm, w713276⟩
        rw [w715144, if_neg hn]
        have w919490 := (Λ.w683382 i).ite_eq_one_sub_sq_mul_weierstrassP (Λ.w722624 i * w065344) h (Λ.w722624 i * ζ)
        rw [if_neg w713276] at w919490
        have w361782 := sub_smul_dslope (w312367 Λ ℓ i) w065344 ζ
        rw [hS0, sub_zero, smul_eq_mul] at w361782
        simp only [v885827.v617636]
        rw [← w919490, ← w361782]
        field_simp
    rw [heq.differentiableAt_iff]
    have w317364 : DifferentiableAt ℂ (dslope (w312367 Λ ℓ i) w065344) w065344 :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (w872716 Λ ℓ i).differentiableOn).differentiableAt Filter.univ_mem
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept (Λ.w683382 i) (Λ.w722624 i * w065344))
        (Λ.w722624 i * w065344) := ((Λ.w683382 i).analyticAt_weierstrassPExcept _).differentiableAt
    have w745081 : DifferentiableAt ℂ (fun ζ : ℂ => Λ.w722624 i * ζ) w065344 := differentiableAt_id.const_mul _
    have hP' : DifferentiableAt ℂ (fun ζ : ℂ =>
        PeriodPair.weierstrassPExcept (Λ.w683382 i) (Λ.w722624 i * w065344) (Λ.w722624 i * ζ)) w065344 :=
      hP.comp w065344 w745081
    have hq : DifferentiableAt ℂ (fun ζ : ℂ => (Λ.w722624 i * ζ - Λ.w722624 i * w065344) ^ 2) w065344 :=
      (w745081.sub_const _).pow 2
    exact (((w317364.pow 2).div_const _).mul (((hq.mul hP').add_const 1).sub (hq.div_const _))).sub
      (((w872716 Λ ℓ i w065344).pow 2).mul_const _)
  · have hopen : ∀ᶠ ζ in 𝓝 w065344, Λ.w722624 i * ζ ∉ ((Λ.w683382 i).lattice : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        ((Λ.w683382 i).isClosed_lattice.isOpen_compl.mem_nhds h)
    have heq : w715144 Λ ℓ i =ᶠ[𝓝 w065344] fun ζ => w312367 Λ ℓ i ζ ^ 2 * Λ.v617636 i (Λ.w722624 i * ζ) := by
      filter_upwards [hopen] with ζ hζ
      unfold w715144; exact if_neg (fun hm => hζ hm)
    rw [heq.differentiableAt_iff]
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassP (Λ.w683382 i)) (Λ.w722624 i * w065344) :=
      (Λ.w683382 i).differentiableOn_weierstrassP.differentiableAt
        ((Λ.w683382 i).isClosed_lattice.isOpen_compl.mem_nhds h)
    simp only [v885827.v617636]
    exact ((w872716 Λ ℓ i w065344).pow 2).mul
      ((hP.comp w065344 (differentiableAt_id.const_mul _)).sub_const _)

end w577132

lemma w938771 {l : ℂ} (Λ : v885827 l) : ‖w733392.v150566 l‖ ≤ 3 + 1260 * ‖Λ.L1.ω₁‖⁻¹ ^ 4 := by
  have hc : (w733392.v150566 l) ^ 2 / 3 - Λ.L1.g₂ / 4 = l := by
    have h := congrArg (fun p => p.coeff 1) Λ.w924319
    have hf : w733392.f l = Polynomial.X ^ 3 - Polynomial.C (1 + l) * Polynomial.X ^ 2 +
        Polynomial.C l * Polynomial.X := by
      simp only [w733392.f, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hf] at h
    simp only [w069397] at h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, pow_succ, mul_add, add_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul] at h
    linear_combination h
  set W := ‖Λ.L1.ω₁‖⁻¹ with hW
  have w547309 : 0 ≤ W := by positivity
  obtain ⟨hsum, hle⟩ := w733392.w556726.w620418 Λ.L1 Λ.w950841
  have w159613 := (w733392.w556726.w300230 Λ.L1 Λ.w950841).2
  have w167635 : ∀ w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ ≤ W * ‖(w : ℂ)‖⁻¹ ^ 3 := by
    intro w
    rw [norm_inv, norm_pow, ← inv_pow]
    by_cases hw : (w : ℂ) = 0
    · simp [hw]
    · have h1 : ‖(w : ℂ)‖⁻¹ ≤ W := by
        rw [hW]; exact inv_anti₀ (norm_pos_iff.mpr (w783217 _ Λ.w950841).1) (w159613 w w.2 hw)
      rw [pow_succ]
      nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg (w : ℂ))) 3]
  have w344415 : Summable fun w : Λ.L1.lattice => W * ‖(w : ℂ)‖⁻¹ ^ 3 := hsum.mul_left W
  have hs1 : Summable fun w : Λ.L1.lattice => ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) w167635 w344415
  have hG : ‖Λ.L1.G 4‖ ≤ 21 * W ^ 4 := by
    calc ‖Λ.L1.G 4‖ ≤ ∑' w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' w : Λ.L1.lattice, W * ‖(w : ℂ)‖⁻¹ ^ 3 := Summable.tsum_le_tsum w167635 hs1 w344415
      _ = W * ∑' w : Λ.L1.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := tsum_mul_left
      _ ≤ W * (21 * W ^ 3) := by gcongr
      _ = 21 * W ^ 4 := by ring
  have hg2 : ‖Λ.L1.g₂‖ ≤ 1260 * W ^ 4 := by
    rw [PeriodPair.g₂, norm_mul]; norm_num; linarith
  have hq : l ^ 2 = l - 1 + 3 * Λ.L1.g₂ / 4 := by
    have : w733392.v150566 l = -(1 + l) := rfl
    rw [this] at hc; linear_combination (3 : ℂ) * hc
  have hx : ‖l‖ ^ 2 ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
    rw [← norm_pow, hq]
    calc ‖l - 1 + 3 * Λ.L1.g₂ / 4‖ ≤ ‖l - 1‖ + ‖3 * Λ.L1.g₂ / 4‖ := norm_add_le _ _
      _ ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
        have := norm_sub_le l 1
        rw [norm_div, norm_mul]; norm_num at this ⊢; linarith
  have w625837 : 0 ≤ W ^ 4 := by positivity
  have hl : ‖l‖ ≤ 2 + 945 * W ^ 4 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [norm_nonneg l]
  have : w733392.v150566 l = -(1 + l) := rfl
  rw [this, norm_neg]
  calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

end w733392.w556726.w442172

namespace w733392.w556726.w442172

open w733392.w556726 w733392.w556726.A Filter Topology

section Bounds

variable {l : ℂ} (Λ : v885827 l) (ℓ : ℕ) (i : Fin 4)

lemma w411357 (u : ℂ) (a : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * (u + a))‖ = ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  rw [mul_add, Complex.sin_add, mul_comm (Real.pi : ℂ) (a : ℂ), Complex.sin_int_mul_pi, mul_zero,
    add_zero, norm_mul]
  have := Complex.sin_sq_add_cos_sq ((a : ℂ) * Real.pi)
  rw [Complex.sin_int_mul_pi] at this
  have h2 : Complex.cos ((a : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3, mul_one]

lemma w713612 (ζ : ℂ) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i)) :
    ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * w222087 Λ i))‖ ≤
      Real.exp (Real.pi * (|ζ.im| + A.w545725 ℓ + 2)) := by
  refine (w177957 _).trans (Real.exp_le_exp.mpr ?_)
  have e : ((Real.pi : ℂ) * (ζ - k * w222087 Λ i)).im = Real.pi * (ζ.im - k * (w222087 Λ i).im) := by simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  have := w685228 Λ ℓ i k hk
  have := abs_sub ζ.im (k * (w222087 Λ i).im)
  nlinarith [Real.pi_pos]

lemma w803115 (ζ : ℂ) :
    ‖w312367 Λ ℓ i ζ‖ ≤ Real.exp ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.w545725 ℓ + 2))) := by
  unfold w312367
  rw [norm_prod]
  calc _ ≤ ∏ _k ∈ Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i),
        Real.exp (Real.pi * (|ζ.im| + A.w545725 ℓ + 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => w713612 Λ ℓ i ζ k hk)
    _ = _ := by rw [Finset.prod_const, w838887, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma w970412 (ζ w065344 : ℂ) (h0 : Λ.w722624 i * w065344 ∈ (Λ.w683382 i).lattice)
    (hI0 : |w065344.im| < A.w545725 ℓ + 2) (hd : ‖ζ - w065344‖ ≤ 1 / 2) :
    ‖w312367 Λ ℓ i ζ‖ ≤
      30 * ‖ζ - w065344‖ * Real.exp ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.w545725 ℓ + 2))) := by
  obtain ⟨a, b, hab⟩ := ((w052388 Λ i).2.1 _).mp h0
  have hz : w065344 = a + b * w222087 Λ i := mul_left_cancel₀ (w052388 Λ i).1 hab
  have hb := w379570 Λ ℓ i b (by rw [hz] at hI0; simpa using hI0)
  set B := Real.exp (Real.pi * (|ζ.im| + A.w545725 ℓ + 2))
  have hB1 : 1 ≤ B := Real.one_le_exp (by have := Real.pi_pos; unfold A.w545725; positivity)
  unfold w312367
  rw [← Finset.mul_prod_erase _ _ hb, norm_mul, norm_prod]
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * (ζ - b * w222087 Λ i))‖ ≤ 30 * ‖ζ - w065344‖ := by
    have e : ζ - b * w222087 Λ i = (ζ - w065344) + a := by rw [hz]; ring
    rw [e, w411357]
    refine (w835577 _ (1 / 2) hd).trans ?_
    have hp := Real.pi_lt_d2
    have he : Real.exp (Real.pi * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have w441559 : Real.exp 2 ≤ 7.39 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.pi * Real.exp (Real.pi * (1 / 2)) ≤ 30 := by nlinarith [Real.pi_pos, Real.exp_pos (Real.pi * (1 / 2))]
    nlinarith [norm_nonneg (ζ - w065344)]
  have h2 : ∏ k ∈ (Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i)).erase b,
      ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * w222087 Λ i))‖ ≤
        Real.exp ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.w545725 ℓ + 2))) := by
    calc _ ≤ ∏ _k ∈ (Finset.Icc (-(A.w176945 Λ ℓ i : ℤ)) (A.w176945 Λ ℓ i)).erase b, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun k hk => w713612 Λ ℓ i ζ k (Finset.mem_of_mem_erase hk))
      _ = B ^ (2 * A.w176945 Λ ℓ i) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hb, w838887]; rfl
      _ ≤ B ^ (2 * A.w176945 Λ ℓ i + 1) := pow_le_pow_right₀ hB1 (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc _ ≤ 30 * ‖ζ - w065344‖ * Real.exp ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.w545725 ℓ + 2))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := rfl

lemma w374617 (ζ : ℂ) (hI : |ζ.im| ≤ A.w545725 ℓ + 3 / 2) (hn : Λ.w722624 i * ζ ∉ (Λ.w683382 i).lattice)
    (hℓ : 1 ≤ (ℓ : ℝ)) (hτ : ‖(Λ.w683382 i).ω₂ / (Λ.w683382 i).ω₁‖ ≤ ℓ) :
    ‖w715144 Λ ℓ i ζ‖ ≤ Real.exp (2 * ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.w545725 ℓ + 2)))) *
      (900 * ‖(Λ.w683382 i).ω₁‖⁻¹ ^ 2 + 252 * (ℓ : ℝ) ^ 2 * ‖(Λ.w683382 i).ω₁‖⁻¹ ^ 2 +
        ‖w733392.v150566 l‖ / 3) := by
  obtain ⟨hϖ, w119982, w783453, w418967⟩ := w052388 Λ i
  set L := Λ.w683382 i with hL
  set ϖ := Λ.w722624 i with w026115
  set P := (2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.w545725 ℓ + 2)) with w799076
  set W := ‖L.ω₁‖⁻¹ with hW
  have w700684 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (w783217 L w418967).1
  have w547309 : 0 ≤ W := by positivity
  have w131727 : ‖ϖ‖⁻¹ ≤ W := inv_anti₀ w700684 w783453
  have w778463 : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
  obtain ⟨y, hy, w590547⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0, L.lattice.zero_mem⟩ (ϖ * ζ)
  set z := ϖ * ζ - y with w080598
  have w333658 : z ≠ 0 := fun h => hn (by rw [sub_eq_zero] at h; rw [h]; exact hy)
  have w752278 : ∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖ := by
    intro w hw
    have h1 := Metric.infDist_le_dist_of_mem (x := ϖ * ζ) (Submodule.add_mem _ (show y ∈ L.lattice from hy) hw)
    rw [w590547, dist_eq_norm, dist_eq_norm] at h1
    rw [w080598, show ϖ * ζ - y - w = ϖ * ζ - (y + w) by ring]; exact h1
  obtain ⟨-, ha, hP⟩ := w733392.w556726.w662520 L w418967 z w333658 w752278
  have hwp : PeriodPair.weierstrassP L (ϖ * ζ) = PeriodPair.weierstrassP L z := by
    rw [w080598]; exact ((L.weierstrassP_sub_coe (ϖ * ζ) ⟨y, hy⟩)).symm
  have hmax : max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 := by
    have h1 := ha.trans hτ
    apply max_le <;> nlinarith [norm_nonneg (z / L.ω₁)]
  have hx : ‖Λ.v617636 i (ϖ * ζ)‖ ≤ ‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖w733392.v150566 l‖ / 3) := by
    unfold v885827.v617636
    rw [← hL, hwp]
    have t1 := norm_sub_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (-(1 / z ^ 2))
    have t2 : ‖PeriodPair.weierstrassP L z - w733392.v150566 l / 3‖ ≤
        ‖PeriodPair.weierstrassP L z‖ + ‖w733392.v150566 l‖ / 3 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
    have w823203 : ‖PeriodPair.weierstrassP L z‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖z‖⁻¹ ^ 2 := by
      have := norm_add_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (1 / z ^ 2)
      rw [sub_add_cancel] at this
      calc _ ≤ _ := this
        _ = _ := by rw [one_div, norm_inv, norm_pow, inv_pow]
    have w748634 : 252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * W ^ 2 ≤ 252 * (ℓ : ℝ) ^ 2 * W ^ 2 := by
      gcongr
    linarith
  have hS := w803115 Λ ℓ i ζ
  rw [← w799076] at hS
  have hS2 : ‖w312367 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add, sq]
    exact mul_le_mul hS hS (norm_nonneg _) (Real.exp_pos _).le
  have w712974 : ‖w312367 Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 900 * Real.exp (2 * P) * W ^ 2 := by
    by_cases hc : ‖ϖ‖ / 2 ≤ ‖z‖
    · have : ‖z‖⁻¹ ≤ 2 * W := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr w333658) (by positivity)]
        have : (2 * W)⁻¹ = ‖L.ω₁‖ / 2 := by rw [hW]; field_simp
        rw [this]; linarith
      have h4 : ‖z‖⁻¹ ^ 2 ≤ 4 * W ^ 2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
      nlinarith [Real.exp_pos (2 * P), sq_nonneg ‖w312367 Λ ℓ i ζ‖, sq_nonneg W]
    · have hc' : ‖z‖ < ‖ϖ‖ / 2 := not_le.mp hc
      set w065344 := y / ϖ with w396909
      have hy0 : ϖ * w065344 = y := by rw [w396909]; field_simp
      have hd : ‖ζ - w065344‖ = ‖z‖ / ‖ϖ‖ := by
        rw [w080598, ← hy0, ← mul_sub, norm_mul]; field_simp
      have w469865 : ‖ζ - w065344‖ < 1 / 2 := by rw [hd, div_lt_iff₀ w778463]; linarith
      have hI0 : |w065344.im| < A.w545725 ℓ + 2 := by
        have h1 := Complex.abs_im_le_norm (ζ - w065344)
        rw [Complex.sub_im] at h1
        have := abs_sub_abs_le_abs_sub w065344.im ζ.im
        rw [abs_sub_comm] at h1
        linarith
      have w808170 := w970412 Λ ℓ i ζ w065344 (by rw [hy0]; exact hy) hI0 w469865.le
      rw [← w799076] at w808170
      have hz2 : ‖z‖ = ‖ϖ‖ * ‖ζ - w065344‖ := by rw [hd]; field_simp
      have hpos : 0 < ‖ζ - w065344‖ := by
        rw [hd]; exact div_pos (norm_pos_iff.mpr w333658) w778463
      have : ‖w312367 Λ ℓ i ζ‖ * ‖z‖⁻¹ ≤ 30 * Real.exp P * W := by
        rw [hz2, mul_inv, ← mul_assoc]
        calc ‖w312367 Λ ℓ i ζ‖ * ‖ϖ‖⁻¹ * ‖ζ - w065344‖⁻¹ = ‖w312367 Λ ℓ i ζ‖ * ‖ζ - w065344‖⁻¹ * ‖ϖ‖⁻¹ := by ring
          _ ≤ 30 * Real.exp P * ‖ϖ‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, div_le_iff₀ hpos]
            have : 30 * ‖ζ - w065344‖ * Real.exp P = 30 * Real.exp P * ‖ζ - w065344‖ := by ring
            linarith
          _ ≤ 30 * Real.exp P * W := by gcongr
      have h5 := mul_le_mul this this (by positivity) (by positivity)
      rw [show 2 * P = P + P by ring, Real.exp_add]
      nlinarith
  unfold w715144
  rw [if_neg hn, norm_mul, norm_pow]
  calc ‖w312367 Λ ℓ i ζ‖ ^ 2 * ‖Λ.v617636 i (ϖ * ζ)‖
      ≤ ‖w312367 Λ ℓ i ζ‖ ^ 2 * (‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖w733392.v150566 l‖ / 3)) := by gcongr
    _ = ‖w312367 Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 +
          ‖w312367 Λ ℓ i ζ‖ ^ 2 * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖w733392.v150566 l‖ / 3) := by ring
    _ ≤ 900 * Real.exp (2 * P) * W ^ 2 +
          Real.exp (2 * P) * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖w733392.v150566 l‖ / 3) := by
        gcongr
    _ = _ := by ring

end Bounds

end w733392.w556726.w442172

namespace w733392.w556726.w442172

open w733392.w556726 w733392.w556726.A Filter Topology

lemma w444732 (ℓ Y K x : ℝ) (hl : 46000 ≤ ℓ) (hY : 100 ≤ Y) (hK : 2 * K + 1 ≤ 5 * ℓ * Y)
    (hx : 0 ≤ x) (hx' : x ≤ Y + 3 / 2) :
    2 * ((2 * K + 1) * (Real.pi * (x + Y + 2))) + 3 * ℓ ≤ 71 * ℓ * Y ^ 2 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h0 : Real.pi * (x + Y + 2) ≤ 3.15 * (2 * Y + 3.5) := by nlinarith
  have h1 : (2 * K + 1) * (Real.pi * (x + Y + 2)) ≤ (5 * ℓ * Y) * (3.15 * (2 * Y + 3.5)) :=
    mul_le_mul hK h0 (by positivity) (by positivity)
  have h2 : 110.25 * Y + 3 ≤ 8 * Y ^ 2 := by nlinarith
  have h3 : ℓ * (110.25 * Y + 3) ≤ ℓ * (8 * Y ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma w669561 (ℓ W w352017 A : ℝ) (hl : 46000 ≤ ℓ) (hW : 0 ≤ W) (hW' : W ≤ Real.exp (ℓ / 100))
    (w537358 : 0 ≤ w352017) (w569769 : w352017 ≤ Real.exp (ℓ / 100)) (hA : A ≤ 3 + 1260 * w352017 ^ 4) :
    900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ Real.exp (3 * ℓ) := by
  set Q := Real.exp ℓ with hQ
  have w146387 : 46001 ≤ Q := by have := Real.add_one_le_exp ℓ; linarith
  have w390048 : W ^ 2 ≤ Q := by
    calc W ^ 2 ≤ Real.exp (ℓ / 100) ^ 2 := pow_le_pow_left₀ hW hW' 2
      _ = Real.exp (ℓ / 50) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have w625837 : w352017 ^ 4 ≤ Q := by
    calc w352017 ^ 4 ≤ Real.exp (ℓ / 100) ^ 4 := pow_le_pow_left₀ w537358 w569769 4
      _ = Real.exp (ℓ / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have w667311 : ℓ ^ 2 ≤ 4 * Q := by
    have h1 := Real.add_one_le_exp (ℓ / 2)
    have h2 : Real.exp (ℓ / 2) ^ 2 = Q := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
    nlinarith [Real.exp_pos (ℓ / 2)]
  have h3 : Real.exp (3 * ℓ) = Q ^ 3 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have w275941 : 0 ≤ W ^ 2 := sq_nonneg W
  have h4 : 252 * ℓ ^ 2 * W ^ 2 ≤ 252 * (4 * Q) * Q := by gcongr
  have w427030 : A / 3 ≤ 1 + 420 * Q := by linarith
  have hsum : 900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ 1008 * Q ^ 2 + 1320 * Q + 1 := by nlinarith
  have h5 : 46001 * Q ^ 2 ≤ Q ^ 3 := by
    rw [pow_succ Q 2]; nlinarith [sq_nonneg Q]
  nlinarith

end w733392.w556726.w442172

namespace w733392.w556726

open w733392.w556726.A w733392.w556726.w442172 Filter Topology

theorem w442172.w851556 (w032940 : w733392.w556726.A.w400043) (h2f : w733392.w556726.A.w240517) : w733392.w556726.A.w649044 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.w006114
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  obtain ⟨e1, e2⟩ := w032940 l Λ ℓ K1 ι l1 r H
  have hg := w096066 Λ ℓ (by linarith) t1 t2 i
  have hc := v708517 Λ ℓ H.w006114 i hg
  have w843468 : ‖(Λ.w683382 i).ω₂ / (Λ.w683382 i).ω₁‖ ≤ ℓ := by
    fin_cases i <;> first | simpa [v885827.w683382] using t1 | simpa [v885827.w683382] using t2
  have w703229 : ‖(Λ.w683382 i).ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) := by
    fin_cases i <;> first | simpa [v885827.w683382] using e1 | simpa [v885827.w683382] using e2
  have hY : 100 ≤ A.w545725 ℓ := by
    unfold A.w545725; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  have hC := w669561 ℓ _ _ _ hl (by positivity) w703229 (by positivity) e1 (w938771 Λ)
  have hϖ := (w052388 Λ i).1
  refine ⟨fun ζ hζ => (w485640 Λ ℓ i ζ (by have : |ζ.im| ≤ A.w545725 ℓ + 1 := hζ; linarith)).differentiableWithinAt,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have hS := w803115 Λ ℓ i ζ
    have hN := w444732 ℓ (A.w545725 ℓ) (A.w176945 Λ ℓ i) |ζ.im| hl hY hc (abs_nonneg _) (by linarith)
    calc ‖w312367 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.w545725 ℓ + 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Real.exp (2 * ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.w545725 ℓ + 2)))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hcont := (w485640 Λ ℓ i ζ (by linarith)).continuousAt
    have htend : Tendsto (fun z => ‖w715144 Λ ℓ i z‖) (𝓝[≠] ζ) (𝓝 ‖w715144 Λ ℓ i ζ‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ ζ := self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[≠] ζ, Λ.w722624 i * z ∉ ((Λ.w683382 i).lattice : Set ℂ) \ {Λ.w722624 i * ζ} :=
      nhdsWithin_le_nhds (w528879 Λ i ζ)
    have h3 : ∀ᶠ z in 𝓝[≠] ζ, |z.im| < A.w545725 ℓ + 3 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
        continuousAt_const (by have : |ζ.im| ≤ A.w545725 ℓ + 1 := hζ; show |ζ.im| < _; linarith))
    refine le_of_tendsto htend ?_
    filter_upwards [h1, h2, h3] with z w713276 hnl w588651
    have hn : Λ.w722624 i * z ∉ (Λ.w683382 i).lattice :=
      fun hm => hnl ⟨hm, fun he => w713276 (mul_left_cancel₀ hϖ he)⟩
    have hb := w374617 Λ ℓ i z w588651.le hn (by linarith) w843468
    have hN := w444732 ℓ (A.w545725 ℓ) (A.w176945 Λ ℓ i) |z.im| hl hY hc (abs_nonneg _) w588651.le
    refine hb.trans ?_
    calc _ ≤ Real.exp (2 * ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|z.im| + A.w545725 ℓ + 2)))) *
          Real.exp (3 * ℓ) := by gcongr
      _ = Real.exp (2 * ((2 * A.w176945 Λ ℓ i + 1) * (Real.pi * (|z.im| + A.w545725 ℓ + 2))) + 3 * ℓ) := by
          rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hN

end w733392.w556726

namespace w733392.w556726.w442172

open w733392.w556726 w733392.w556726.A Filter Topology

section w389865

variable {l : ℂ} (Λ : v885827 l) (ℓ : ℕ)

lemma w783725 (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.w722624 i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := w783217 _ Λ.w950841
  obtain ⟨w747348, w583709⟩ := w783217 _ Λ.w244363
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.w950841.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have w066881 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.w244363.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr w747348), one_mul] at this; exact this
  have w894543 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (w733392.w556726.w300230 Λ.L2 Λ.w244363).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.w646646.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : v066965 Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have w238492 : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |v066965 Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ w238492]
    linarith
  have w513502 := hM 0 1
  have w957858 := hM 1 1
  fin_cases i <;> simp only [ev, v885827.w722624, v885827.w187560, v885827.w309980] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr w583709
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

lemma w169217 (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4)
    (t s : ℂ) (hs : ‖s‖ ≤ 1) : |(w882505 Λ ℓ i t s).im| ≤ |t.im| + 1 := by
  have h1 := w783725 Λ ℓ hM hℓ i
  have e : (w882505 Λ ℓ i t s).im = t.im + (s * (ev Λ ℓ i / Λ.w722624 i)).im := by
    simp only [w882505]; rw [mul_div_assoc]; simp
  rw [e]
  have h2 := Complex.abs_im_le_norm (s * (ev Λ ℓ i / Λ.w722624 i))
  rw [norm_mul] at h2
  have h3 : ‖s‖ * ‖ev Λ ℓ i / Λ.w722624 i‖ ≤ 1 := by nlinarith [norm_nonneg s, norm_nonneg (ev Λ ℓ i / Λ.w722624 i)]
  have := abs_add_le t.im (s * (ev Λ ℓ i / Λ.w722624 i)).im
  linarith

lemma w255502 (F : MvPolynomial (Fin 4) ℤ) (g : ℂ → ℂ) (h : ℂ → ℂ) (x : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x)
    (hX : ∀ i, DifferentiableAt ℂ (w715144 Λ ℓ i) (w882505 Λ ℓ i (g x) (h x))) :
    DifferentiableAt ℂ (fun y => w825127 Λ ℓ F (g y) (h y)) x := by
  have hz : ∀ i, DifferentiableAt ℂ (fun y => w882505 Λ ℓ i (g y) (h y)) x := fun i => by
    unfold w882505; fun_prop
  have hS : ∀ i, DifferentiableAt ℂ (fun y => w312367 Λ ℓ i (w882505 Λ ℓ i (g y) (h y))) x :=
    fun i => (w872716 Λ ℓ i _).comp x (hz i)
  have hX' : ∀ i, DifferentiableAt ℂ (fun y => w715144 Λ ℓ i (w882505 Λ ℓ i (g y) (h y))) x :=
    fun i => by have := (hX i).comp x (hz i); exact this
  unfold w825127
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => ((hS i).pow _).mul ((hX' i).pow _)

lemma w797177 (F : MvPolynomial (Fin 4) ℤ) (w795580 : ∀ i, F.degreeOf i < w407988 ℓ) :
    F.support.card ≤ w407988 ℓ ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := F.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range (w407988 ℓ)) (fun m => (m : Fin 4 → ℕ))
    (fun m hm => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (w795580 i))
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset] at h
  simpa using h

lemma w600257 (ℓ : ℕ) (hl : 46000 ≤ ℓ) :
    (w407988 ℓ ^ 4 : ℝ) * 2 ^ w445784 ℓ * Real.exp (71 * ℓ * A.w545725 ℓ ^ 2) ^ (4 * w407988 ℓ) ≤ w064955 ℓ := by
  have hl' : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have w229152 : w407988 ℓ ^ 4 ≤ 2 ^ w445784 ℓ := by
    calc w407988 ℓ ^ 4 = ℓ ^ 56 := by unfold w407988; ring
      _ ≤ (2 ^ ℓ) ^ 56 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 56
      _ = 2 ^ (56 * ℓ) := by rw [←     pow_mul, mul_comm]
      _ ≤ 2 ^ w445784 ℓ := by
        apply Nat.pow_le_pow_right     (by norm_num)
        unfold w445784 w407988
        have : 1 ≤ ℓ ^ 27 := Nat.one_le_pow _ _ (by omega)
        calc 56 * ℓ ≤ 56 * ℓ * ℓ ^     27 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * 10 ^ 5 * (ℓ ^ 14)    ^ 2 := by ring_nf; omega
  have w025165 : (w407988 ℓ ^ 4 : ℝ) ≤ 2 ^ w445784 ℓ := by exact_mod_cast w229152
  have h2 : (2 : ℝ) ^ w445784 ℓ ≤ Real.exp (w445784 ℓ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
  have hE : Real.exp (71 * ℓ * A.w545725 ℓ ^ 2) ^ (4 * w407988 ℓ) =
      Real.exp ((4 * w407988 ℓ : ℕ) * (71 * ℓ * A.w545725 ℓ ^ 2)) := by rw [Real.exp_nat_mul]
  rw [hE, w064955]
  calc (w407988 ℓ ^ 4 : ℝ) * 2 ^ w445784 ℓ * Real.exp ((4 * w407988 ℓ : ℕ) * (71 * ℓ * A.w545725 ℓ ^ 2))
      ≤ Real.exp (w445784 ℓ) * Real.exp (w445784 ℓ) * Real.exp ((4 * w407988 ℓ : ℕ) * (71 * ℓ * A.w545725 ℓ ^ 2)) := by
        have hA : (w407988 ℓ ^ 4 : ℝ) * 2 ^ w445784 ℓ ≤ Real.exp (w445784 ℓ) * Real.exp (w445784 ℓ) :=
          mul_le_mul (w025165.trans h2) h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (2 * w445784 ℓ + (4 * w407988 ℓ : ℕ) * (71 * ℓ * A.w545725 ℓ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (w687699 ℓ * w445784 ℓ / 2) := by
        apply Real.exp_le_exp.mpr
        unfold w687699 A.w545725 w445784 w407988
        push_cast
        have hd : (0 : ℝ) ≤ (ℓ : ℝ) ^ 28 := by positivity
        have : (4 * (ℓ : ℝ) ^ 14) * (71 * ℓ * ((ℓ : ℝ) ^ 7) ^ 2) = 284 * ℓ * (ℓ : ℝ) ^ 28 := by ring
        rw [this]
        have hu : ((ℓ : ℝ) ^ 14) ^ 2 = (ℓ : ℝ) ^ 28 := by ring
        rw [hu]
        have h5 : 4 * 10 ^ 5 + 284 * (ℓ : ℝ) ≤ 10 ^ 5 * ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 hd]

end w389865

end w733392.w556726.w442172

namespace w733392.w556726

open w733392.w556726.A w733392.w556726.w442172 Filter Topology

theorem w442172.w447465 (w032940 : w733392.w556726.A.w400043) (h2f : w733392.w556726.A.w240517) (h2g : w733392.w556726.A.w311539) :
    w733392.w556726.A.w371817 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F w795580 w639332
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.w006114
  have hℓ : (1 : ℝ) ≤ ℓ := by linarith
  have hM := h2g l Λ ℓ K1 ι l1 r H
  have w300559 := w442172.w851556 w032940 h2f l Λ ℓ K1 ι l1 r H
  have hX : ∀ i (t s : ℂ), |t.im| ≤ A.w545725 ℓ → ‖s‖ ≤ 1 →
      DifferentiableAt ℂ (w715144 Λ ℓ i) (w882505 Λ ℓ i t s) := fun i t s ht hs =>
    w485640 Λ ℓ i _ (by have := w169217 Λ ℓ hM hℓ i t s hs; linarith)
  refine ⟨fun s hs t ht => ?_, fun t ht s hs => ?_, fun t s => ?_, fun t s ht hs => ?_⟩
  · exact (w255502 Λ ℓ F (fun y => y) (fun _ => s) t differentiableAt_id (differentiableAt_const _)
      (fun i => hX i t s ht hs)).differentiableWithinAt
  · have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact (w255502 Λ ℓ F (fun _ => t) (fun y => y) s (differentiableAt_const _) differentiableAt_id
      (fun i => hX i t s ht hs')).differentiableWithinAt
  · unfold w825127
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : w882505 Λ ℓ i (t + 1) s = w882505 Λ ℓ i t s + 1 := by simp only [w882505]; ring
    rw [e, pow_mul, pow_mul, w919932, w088398]
  · set E := Real.exp (71 * ℓ * A.w545725 ℓ ^ 2)
    have w400209 : 1 ≤ E := Real.one_le_exp (by unfold A.w545725; positivity)
    have hb : ∀ i, ‖w312367 Λ ℓ i (w882505 Λ ℓ i t s)‖ ^ 2 ≤ E ∧ ‖w715144 Λ ℓ i (w882505 Λ ℓ i t s)‖ ≤ E :=
      fun i => (w300559 i).2 _ (by have := w169217 Λ ℓ hM hℓ i t s hs; linarith)
    unfold w825127
    refine (norm_sum_le _ _).trans ?_
    have w220495 : ∀ m ∈ F.support, ‖((F.coeff m : ℤ) : ℂ) *
        ∏ i, w312367 Λ ℓ i (w882505 Λ ℓ i t s) ^ (2 * (w407988 ℓ - m i)) * w715144 Λ ℓ i (w882505 Λ ℓ i t s) ^ m i‖ ≤
        2 ^ w445784 ℓ * E ^ (4 * w407988 ℓ) := by
      intro m hm
      rw [norm_mul, norm_prod]
      have hc : ‖((F.coeff m : ℤ) : ℂ)‖ ≤ 2 ^ w445784 ℓ := by
        rw [Complex.norm_intCast]; exact_mod_cast w639332 m
      have hp : ∏ i, ‖w312367 Λ ℓ i (w882505 Λ ℓ i t s) ^ (2 * (w407988 ℓ - m i)) *
          w715144 Λ ℓ i (w882505 Λ ℓ i t s) ^ m i‖ ≤ ∏ _i : Fin 4, E ^ w407988 ℓ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hmi : m i ≤ w407988 ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (w795580 i).le
        rw [norm_mul, norm_pow, norm_pow, pow_mul]
        calc (‖w312367 Λ ℓ i (w882505 Λ ℓ i t s)‖ ^ 2) ^ (w407988 ℓ - m i) * ‖w715144 Λ ℓ i (w882505 Λ ℓ i t s)‖ ^ m i
            ≤ E ^ (w407988 ℓ - m i) * E ^ m i := by
              gcongr
              · exact (hb i).1
              · exact (hb i).2
          _ = E ^ w407988 ℓ := by rw [← pow_add, Nat.sub_add_cancel hmi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (w407988 ℓ) 4] at hp
      exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc _ ≤ ∑ _m ∈ F.support, (2 : ℝ) ^ w445784 ℓ * E ^ (4 * w407988 ℓ) := Finset.sum_le_sum w220495
      _ = F.support.card * (2 ^ w445784 ℓ * E ^ (4 * w407988 ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (w407988 ℓ ^ 4 : ℕ) * (2 ^ w445784 ℓ * E ^ (4 * w407988 ℓ)) := by
          gcongr; exact_mod_cast w797177 ℓ F w795580
      _ ≤ w064955 ℓ := by push_cast; rw [← mul_assoc]; exact w600257 ℓ H.w006114

end w733392.w556726
