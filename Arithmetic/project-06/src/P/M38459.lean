module

public import P.M93813

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}

private noncomputable def v339629 (x : ℕ × ZMod p × ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p z₁ ^ (x.1 + 1) * qParam p z₂ ^ (x.2.2 + 1)

private noncomputable def w764095 (c : w708722 p) (ψ : v167553 p) (x : ℕ × ZMod p × ℕ)
    (z₁ z₂ : ℂ) : ℂ :=
  (w205162 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - v339629 x z₁ z₂)

private noncomputable def w691888 (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  ZMod.stdAddChar x.2 * qParam p z ^ (x.1 + 1)

private noncomputable def w703153 (c : w708722 p) (ψ : v167553 p) (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  (c ψ 0 (w805648 (x.1 + 1 : ℕ) x.2 0) : ℂ) * Complex.log (1 - w691888 x z)

private noncomputable def w946318 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p z₂ ^ d - ZMod.stdAddChar b * qParam p z₁ ^ a) ^ (w205162 c ψ a b d).toNat

private theorem w045729 (τ₁ τ₂ : ℍ) :
    w687274 c ψ τ₁ τ₂ = ∑' x, w764095 c ψ x τ₁ τ₂ := rfl

private theorem w854358 (τ : ℍ) : w693188 0 c ψ τ = ∑' x, w703153 c ψ x τ := rfl

private theorem w652150 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ZMod p) : 0 ≤ w205162 c ψ a b d := by
  obtain ⟨-, -, -, w800715, hcong, -, w920755, -⟩ := H.2.2 ψ hψ
  unfold w205162
  have hm : -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) := by push_cast; ring
  rw [hm]
  by_cases hle : a * d ≤ m₀
  · by_cases hc : ((a * d : ℕ) : ZMod p) = (w805648 (p := p) a b d).det
    · have h := (w920755 (a * d) (w805648 a b d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ wt t.1 t.2 ψ (w805648 (p := p) (a : ℤ) b (d : ℤ)) (a * d : ℕ) := by
        unfold wt; positivity
      have h0 : (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (w805648 a b d) : ℝ) :=
        le_trans (by positivity) h
      exact_mod_cast h0
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [w800715 _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]

private theorem w583582 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) (τ₁ τ₂ : ℍ) :
    w603106 c ψ m₀ τ₁ τ₂ = w946318 c ψ m₀ τ₁ τ₂ := by
  unfold w603106 w946318
  refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d hd =>
    Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.mem_Icc] at ha hd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (w652150 H hψ ha.1 hd.1 b)
  rw [hn, zpow_natCast, Int.toNat_natCast]

private theorem w547691 (H : w778826 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : v167553 p, ψ.w231743 t → ∀ (m : ℤ) (X : w892617 p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.w138489
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

private theorem w352501 {a d s₁ s₂ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) : √(a * d) ≤ s₁ * a + s₂ * d := by
  rw [Real.sqrt_le_left (by positivity)]
  have w437290 : 0 ≤ a * d := mul_nonneg ha hd
  nlinarith [sq_nonneg (s₁ * a - s₂ * d), mul_le_mul_of_nonneg_right hs w437290]

private theorem w994340 {Y : ℝ} (hY : 0 < Y) : exp (-π * Y / p) < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
  have : 0 < π * Y / p := by positivity
  linarith [show -π * Y / p = -(π * Y / p) by ring]

private theorem w634279 {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ‖qParam p z‖ ≤ exp (-π * Y / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_qParam]
  apply Real.exp_le_exp.mpr
  have h : π * Y / p ≤ 2 * π * z.im / p :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hp.le
  linarith [show -2 * π * z.im / p = -(2 * π * z.im / p) by ring,
    show -π * Y / p = -(π * Y / p) by ring]

private theorem w705010 {y : ℂ} {r : ℝ} (hy : ‖y‖ ≤ r) (hr : r < 1) :
    ‖Complex.log (1 - y)‖ ≤ (1 - r)⁻¹ * ‖y‖ := by
  have hy1 : ‖-y‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_le hy1
  rw [norm_neg, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have hu0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hu1 : ‖y‖ < 1 := lt_of_le_of_lt hy hr
  have w573381 : (1 - ‖y‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have w961853 : 0 ≤ (1 - ‖y‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have key : ‖y‖ * ((1 - ‖y‖) * (1 - ‖y‖)⁻¹) = ‖y‖ := by
    rw [mul_inv_cancel₀ (by linarith), mul_one]
  calc ‖y‖ ^ 2 * (1 - ‖y‖)⁻¹ / 2 + ‖y‖ ≤ (1 - ‖y‖)⁻¹ * ‖y‖ := by
        nlinarith [mul_nonneg (mul_nonneg hu0 hu0) w961853]
    _ ≤ (1 - r)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right w573381 hu0

private theorem w536467 {ρ₁ ρ₂ : ℝ} (w519175 : 0 ≤ ρ₁) (h₁ : ρ₁ < 1) (w706071 : 0 ≤ ρ₂)
    (h₂ : ρ₂ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p × ℕ => M * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  have g₁ : Summable fun i : ℕ => ρ₁ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one w519175 h₁)
  have g₂ : Summable fun j : ℕ => ρ₂ ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one w706071 h₂)
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => ρ₂ ^ (j + 1))
      Summable.of_finite g₂ (fun _ => zero_le_one) (fun j => by positivity)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ₁ ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left _

private theorem w513172 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p => M * (ρ ^ (x.1 + 1) * 1) := by
  have g₁ : Summable fun i : ℕ => ρ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ ^ (i + 1)) (g := fun _ : ZMod p => (1 : ℝ))
    g₁ Summable.of_finite (fun i => by positivity) (fun _ => zero_le_one)).mul_left _

private theorem w889901 {C K s₁ s₂ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : w892617 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) {z₁ z₂ : ℂ}
    (h₁ : exp (K * s₁) * ‖qParam p z₁‖ ≤ ρ₁) (h₂ : exp (K * s₂) * ‖qParam p z₂‖ ≤ ρ₂)
    (w784983 : ρ₁ ≤ 1) (w885717 : ρ₂ ≤ 1) (hρ : ρ₁ * ρ₂ ≤ 1 / 2) (x : ℕ × ZMod p × ℕ) :
    ‖v339629 x z₁ z₂‖ ≤ 1 / 2 ∧
      ‖w764095 c ψ x z₁ z₂‖ ≤ 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  obtain ⟨i, b, j⟩ := x
  have hq₁ : ‖qParam p z₁‖ ≤ ρ₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₁
  have hq₂ : ‖qParam p z₂‖ ≤ ρ₂ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₂
  have w283647 : 0 ≤ ρ₁ := (norm_nonneg _).trans hq₁
  have w998666 : 0 ≤ ρ₂ := (norm_nonneg _).trans hq₂
  have w379370 : ‖v339629 (i, b, j) z₁ z₂‖ = ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) := by
    simp [v339629, ZMod.stdAddChar_apply]
  have w740289 : ‖v339629 (i, b, j) z₁ z₂‖ ≤ 1 / 2 := by
    rw [w379370]
    calc ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) ≤ ρ₁ ^ (i + 1) * ρ₂ ^ (j + 1) := by
          gcongr
      _ ≤ ρ₁ * ρ₂ := mul_le_mul (pow_le_of_le_one w283647 w784983 (by omega))
          (pow_le_of_le_one w998666 w885717 (by omega)) (by positivity) w283647
      _ ≤ 1 / 2 := hρ
  refine ⟨w740289, ?_⟩
  have w463900 : ‖Complex.log (1 - v339629 (i, b, j) z₁ z₂)‖ ≤
      3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1)) := by
    have h := Complex.norm_log_one_add_half_le_self (z := -v339629 (i, b, j) z₁ z₂)
      (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg, w379370] at h
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ) := by
    have h := w352501 (a := ((i + 1 : ℕ) : ℝ)) (d := ((j + 1 : ℕ) : ℝ)) (by positivity)
      (by positivity) hs₁ hs₂ hs
    convert h using 2
    push_cast; ring
  have w639332 : ‖(w205162 c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
    rw [Complex.norm_intCast]
    refine (hc _ _).trans ?_
    calc C * exp (K * √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ))) ≤
          C * exp (K * (s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast; ring
  calc ‖w764095 c ψ (i, b, j) z₁ z₂‖ =
        ‖(w205162 c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ *
          ‖Complex.log (1 - v339629 (i, b, j) z₁ z₂)‖ := norm_mul _ _
    _ ≤ C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) *
          (3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1))) :=
        mul_le_mul w639332 w463900 (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * ((exp (K * s₁) * ‖qParam p z₁‖) ^ (i + 1) *
          (1 * (exp (K * s₂) * ‖qParam p z₂‖) ^ (j + 1))) := by ring
    _ ≤ 3 / 2 * C * (ρ₁ ^ (i + 1) * (1 * ρ₂ ^ (j + 1))) := by gcongr

private theorem w945356 {C K Y₁ Y₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : w892617 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (w019538 : 0 < Y₁) (w049951 : 0 < Y₂) (hY : (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) ≤ Y₁ * Y₂)
    {z₁ z₂ : ℂ} (h₁ : Y₁ < z₁.im) (h₂ : Y₂ < z₂.im) (x : ℕ × ZMod p × ℕ) :
    ‖v339629 x z₁ z₂‖ ≤ 1 / 2 ∧ ‖w764095 c ψ x z₁ z₂‖ ≤
      3 / 2 * C * (exp (-π * Y₁ / p) ^ (x.1 + 1) * (1 * exp (-π * Y₂ / p) ^ (x.2.2 + 1))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < π / p := by positivity
  have hy₁ : 0 < z₁.im := w019538.trans h₁
  have hy₂ : 0 < z₂.im := w049951.trans h₂
  set l : ℝ := π / (p * (K + 1)) with hl
  have w053812 : K * l ≤ π / p := by
    have e : K * l = K / (K + 1) * (π / p) := by rw [hl]; field_simp
    rw [e]
    exact mul_le_of_le_one_left ha.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have w354342 : ∀ {Y y : ℝ}, 0 < y → Y < y →
      exp (K * (l * y)) * exp (-2 * π * y / p) ≤ exp (-π * Y / p) := by
    intro Y y hy w571957
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : -2 * π * y / p = -2 * (π / p) * y := by ring
    have e2 : -π * Y / p = -(π / p) * Y := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right w053812 hy.le, mul_lt_mul_of_pos_left w571957 ha]
  have hs : 1 ≤ 4 * (l * z₁.im) * (l * z₂.im) := by
    have w315725 : Y₁ * Y₂ < z₁.im * z₂.im := mul_lt_mul'' h₁ h₂ w019538.le w049951.le
    have e : 4 * (l * z₁.im) * (l * z₂.im) =
        z₁.im * z₂.im / ((p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2)) := by
      rw [hl]; field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]
    linarith
  have hsum : p / π ≤ Y₁ + Y₂ := by
    have h1 : (p / π) ^ 2 / 4 ≤ Y₁ * Y₂ := by
      refine le_trans ?_ hY
      rw [show ((p : ℝ) / π) ^ 2 / 4 = p ^ 2 * 1 / (4 * π ^ 2) by ring]
      gcongr
      exact one_le_pow₀ (by linarith)
    have h2 : (p / π) ^ 2 ≤ (Y₁ + Y₂) ^ 2 := by nlinarith [sq_nonneg (Y₁ - Y₂)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hρ : exp (-π * Y₁ / p) * exp (-π * Y₂ / p) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_neg_one_lt_half.le
    have h3 : 1 ≤ π / p * (Y₁ + Y₂) := by
      calc (1 : ℝ) = π / p * (p / π) := by field_simp
        _ ≤ π / p * (Y₁ + Y₂) := by gcongr
    linarith [show -π * Y₁ / p + -π * Y₂ / p = -(π / p * (Y₁ + Y₂)) by ring]
  exact w889901 hC hK hc (by positivity) (by positivity) hs
    (by rw [norm_qParam]; exact w354342 hy₁ h₁) (by rw [norm_qParam]; exact w354342 hy₂ h₂)
    (w994340 w019538).le (w994340 w049951).le hρ x

private theorem w508609 {C K ρ : ℝ}
    (hc : ∀ (m : ℤ) (X : w892617 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ))) {z : ℂ}
    (hq : ‖qParam p z‖ ≤ ρ) (hρ : ρ < 1) (x : ℕ × ZMod p) :
    ‖w691888 x z‖ ≤ ρ ∧ ‖w703153 c ψ x z‖ ≤ C * (1 - ρ)⁻¹ * (ρ ^ (x.1 + 1) * 1) := by
  obtain ⟨i, b⟩ := x
  have w401770 : 0 ≤ ρ := (norm_nonneg _).trans hq
  have w379370 : ‖w691888 (i, b) z‖ = ‖qParam p z‖ ^ (i + 1) := by
    simp [w691888, ZMod.stdAddChar_apply]
  have w462571 : ‖qParam p z‖ ^ (i + 1) ≤ ρ ^ (i + 1) := by gcongr
  have w740289 : ‖w691888 (i, b) z‖ ≤ ρ := by
    rw [w379370]
    exact w462571.trans (pow_le_of_le_one w401770 hρ.le (by omega))
  refine ⟨w740289, ?_⟩
  have w463900 := w705010 w740289 hρ
  rw [w379370] at w463900
  have w639332 : ‖(c ψ 0 (w805648 (i + 1 : ℕ) b 0) : ℂ)‖ ≤ C := by
    rw [Complex.norm_intCast]
    simpa using hc 0 (w805648 (i + 1 : ℕ) b 0)
  have w819175 : 0 ≤ C := (norm_nonneg _).trans w639332
  have w573381 : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ‖w703153 c ψ (i, b) z‖ = ‖(c ψ 0 (w805648 (i + 1 : ℕ) b 0) : ℂ)‖ *
        ‖Complex.log (1 - w691888 (i, b) z)‖ := norm_mul _ _
    _ ≤ C * ((1 - ρ)⁻¹ * ‖qParam p z‖ ^ (i + 1)) :=
        mul_le_mul w639332 w463900 (norm_nonneg _) w819175
    _ ≤ C * ((1 - ρ)⁻¹ * ρ ^ (i + 1)) := by gcongr
    _ = C * (1 - ρ)⁻¹ * (ρ ^ (i + 1) * 1) := by ring

private theorem w896114 {y : ℂ} (h : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  have h' := Complex.mem_slitPlane_of_norm_lt_one (z := -y) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h'

private theorem w732232 (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖v339629 x z w‖ < 1) : DifferentiableAt ℂ (fun z => w764095 c ψ x z w) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => v339629 x z w) z := by
    unfold v339629; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (w896114 h))

private theorem w834085 (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖v339629 x w z‖ < 1) : DifferentiableAt ℂ (fun z => w764095 c ψ x w z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => v339629 x w z) z := by
    unfold v339629; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (w896114 h))

private theorem w909651 (x : ℕ × ZMod p) {z : ℂ} (h : ‖w691888 x z‖ < 1) :
    DifferentiableAt ℂ (fun z => w703153 c ψ x z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => w691888 x z) z := by
    unfold w691888; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (w896114 h))

private theorem w445422 (x : ℕ × ZMod p × ℕ) {w : ℂ × ℂ}
    (h : ‖v339629 x w.1 w.2‖ < 1) :
    ContinuousAt (fun w : ℂ × ℂ => w764095 c ψ x w.1 w.2) w := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have hd : ContinuousAt (fun w : ℂ × ℂ => v339629 x w.1 w.2) w := by
    unfold v339629; fun_prop
  exact continuousAt_const.mul ((continuousAt_const.sub hd).clog (w896114 h))

private theorem w311485 (w : ℂ) :
    Differentiable ℂ fun z => w946318 c ψ m₀ z w := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold w946318; fun_prop

private theorem w591047 (w : ℂ) :
    Differentiable ℂ fun z => w946318 c ψ m₀ w z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold w946318; fun_prop

private theorem w861867 : Continuous fun w : ℂ × ℂ => w946318 c ψ m₀ w.1 w.2 := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  unfold w946318; fun_prop

private theorem w663751 {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos (hY.trans_lt hz)]

theorem w778826.w374211 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) :
    ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => w025190 c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := w547691 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with w119769
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have w660186 : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have w019538 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have w899916 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    w945356 (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) w019538 (half_pos hy) hY (w660186 z hz)
      (half_lt_self hy) x
  have hq : ∀ z ∈ U, ‖qParam p z‖ ≤ exp (-π * (2 * D / τ₂.im) / p) := fun z hz =>
    w634279 w019538.le (w660186 z hz)
  have hρ := w994340 (p := p) w019538
  have w800715 : DifferentiableOn ℂ (fun z => ∑' x, w764095 c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (w536467 (by positivity) hρ (by positivity) (w994340 (half_pos hy))
        (3 / 2 * C))
      (fun x z hz => (w732232 x
        (((w899916 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (w899916 x z hz).2)
  have hunit : DifferentiableOn ℂ (fun z => ∑' x, w703153 c ψ x z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (w513172 (by positivity) hρ (C * (1 - exp (-π * (2 * D / τ₂.im) / p))⁻¹))
      (fun x z hz => (w909651 x
        (((w508609 (hc ψ hψ) (hq z hz) hρ x).1).trans_lt hρ)).differentiableWithinAt)
      hU (fun x z hz => (w508609 (hc ψ hψ) (hq z hz) hρ x).2)
  have w137697 : DifferentiableOn ℂ (fun z => qParam p τ₂ ^ (-w070543 1 c ψ m₀) *
      w946318 c ψ m₀ z τ₂ * Complex.exp ((∑' x, w764095 c ψ x z τ₂) + ∑' x, w703153 c ψ x z))
      U :=
    ((differentiableOn_const _).mul (w311485 _).differentiableOn).mul
      (w800715.add hunit).cexp
  refine w137697.congr fun z hz => ?_
  simp only [w025190, w583582 H hψ, w045729, w854358,
    w663751 w019538.le (w660186 z hz)]

theorem w778826.w582458 (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.w231743 t) : ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => w177813 c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := w547691 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with w119769
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have w660186 : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have w019538 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have w899916 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    w945356 (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) w019538 (half_pos hy) hY (w660186 z hz)
      (half_lt_self hy) x
  have w800715 : DifferentiableOn ℂ (fun z => ∑' x, w764095 c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (w536467 (by positivity) (w994340 w019538) (by positivity)
        (w994340 (half_pos hy)) (3 / 2 * C))
      (fun x z hz => (w732232 x
        (((w899916 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (w899916 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have w137697 : DifferentiableOn ℂ (fun z => qParam p z ^ (-w070543 0 c ψ m₀) *
      qParam p τ₂ ^ (-w070543 1 c ψ m₀) * w946318 c ψ m₀ z τ₂ *
        Complex.exp (∑' x, w764095 c ψ x z τ₂)) U :=
    (((hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn.mul
      (differentiableOn_const _)).mul (w311485 _).differentiableOn).mul
      w800715.cexp
  refine w137697.congr fun z hz => ?_
  simp only [w177813, w583582 H hψ, w045729, w663751 w019538.le (w660186 z hz)]

theorem w778826.w669555 (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.w231743 t) : ∃ C : ℝ, ∀ τ₁ : ℍ,
      DifferentiableOn ℂ (fun z => w177813 c ψ m₀ τ₁ (ofComplex z)) {z | C < τ₁.im * z.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := w547691 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₁ => ?_⟩
  have hy := τ₁.im_pos
  set U : Set ℂ := {z | 2 * D < τ₁.im * z.im} with w119769
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have w660186 : ∀ z ∈ U, 2 * D / τ₁.im < z.im := fun z hz => by
    have h : 2 * D < τ₁.im * z.im := hz
    rw [div_lt_iff₀ hy]; linarith [mul_comm τ₁.im z.im]
  have w049951 : 0 < 2 * D / τ₁.im := by positivity
  have hY : D ≤ τ₁.im / 2 * (2 * D / τ₁.im) := le_of_eq (by field_simp)
  have w899916 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    w945356 (z₁ := (τ₁ : ℂ)) hC hK (hc ψ hψ) (half_pos hy) w049951 hY
      (half_lt_self hy) (w660186 z hz) x
  have w800715 : DifferentiableOn ℂ (fun z => ∑' x, w764095 c ψ x τ₁ z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (w536467 (by positivity) (w994340 (half_pos hy)) (by positivity)
        (w994340 w049951) (3 / 2 * C))
      (fun x z hz => (w834085 x
        (((w899916 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (w899916 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have w137697 : DifferentiableOn ℂ (fun z => qParam p τ₁ ^ (-w070543 0 c ψ m₀) *
      qParam p z ^ (-w070543 1 c ψ m₀) * w946318 c ψ m₀ τ₁ z *
        Complex.exp (∑' x, w764095 c ψ x τ₁ z)) U :=
    (((differentiableOn_const _).mul
      (hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn).mul
      (w591047 _).differentiableOn).mul w800715.cexp
  refine w137697.congr fun z hz => ?_
  simp only [w177813, w583582 H hψ, w045729, w663751 w049951.le (w660186 z hz)]

theorem w778826.w323836 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) :
    ∃ C : ℝ, ContinuousOn (fun x : ℍ × ℍ => w177813 c ψ m₀ x.1 x.2)
      {x | C < x.1.im * x.2.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := w547691 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  refine ⟨4 * D, fun x₀ hx₀ => ?_⟩
  have h1 := x₀.1.im_pos
  have h2 := x₀.2.im_pos
  have hx : 4 * D < x₀.1.im * x₀.2.im := hx₀
  have hY : D ≤ x₀.1.im / 2 * (x₀.2.im / 2) := by nlinarith
  set W : Set (ℂ × ℂ) := {w | x₀.1.im / 2 < w.1.im ∧ x₀.2.im / 2 < w.2.im} with hW
  have w909655 : IsOpen W :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have w899916 := fun (x : ℕ × ZMod p × ℕ) (w : ℂ × ℂ) (hw : w ∈ W) =>
    w945356 hC hK (hc ψ hψ) (half_pos h1) (half_pos h2) hY hw.1 hw.2 x
  have w800715 : ContinuousOn (fun w : ℂ × ℂ => ∑' x, w764095 c ψ x w.1 w.2) W :=
    continuousOn_tsum (fun x w hw => (w445422 x
        (((w899916 x w hw).1).trans_lt (by norm_num))).continuousWithinAt)
      (w536467 (by positivity) (w994340 (half_pos h1)) (by positivity)
        (w994340 (half_pos h2)) (3 / 2 * C))
      (fun x w hw => (w899916 x w hw).2)
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have w137697 : ContinuousOn (fun w : ℂ × ℂ => qParam p w.1 ^ (-w070543 0 c ψ m₀) *
      qParam p w.2 ^ (-w070543 1 c ψ m₀) * w946318 c ψ m₀ w.1 w.2 *
        Complex.exp (∑' x, w764095 c ψ x w.1 w.2)) W :=
    ((((hq.comp continuous_fst).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn.mul
      ((hq.comp continuous_snd).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn).mul
      w861867.continuousOn).mul (Complex.continuous_exp.comp_continuousOn w800715)
  have hcoe : Continuous fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)) :=
    (continuous_coe.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd)
  have hmem : ((x₀.1 : ℂ), (x₀.2 : ℂ)) ∈ W := ⟨half_lt_self h1, half_lt_self h2⟩
  have hat := ContinuousAt.comp (f := fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)))
    (w137697.continuousAt (w909655.mem_nhds hmem)) hcoe.continuousAt
  refine (hat.congr (Filter.Eventually.of_forall fun x => ?_)).continuousWithinAt
  simp only [Function.comp_apply, w177813, w583582 H hψ, w045729]

end w461327.E
