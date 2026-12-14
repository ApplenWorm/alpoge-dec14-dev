module
public import P.M57269
public import P.M74018
public import P.M88502
public import P.M30268

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383

namespace w558038

theorem w312403 {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + Real.exp t) ≤ t + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith

theorem w789698 {y Z : ℝ} {k : ℕ} (hy : 0 < y) (w512847 : 1 ≤ Z) (h : y ≤ Z ^ k) :
    Real.log y ≤ k * Z := by
  calc Real.log y ≤ Real.log (Z ^ k) := Real.log_le_log hy h
    _ = k * Real.log Z := Real.log_pow Z k
    _ ≤ k * Z := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Z)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

theorem w611502 {Z ρ w809109 : ℝ} {k : ℕ} (w512847 : 100 ≤ Z) (w064593 : ρ ≤ Z) (w628739 : 0 ≤ w809109) (w208064 : w809109 ≤ Z) :
    Z / ((24 * (w809109 + 1) * Z ^ k)⁻¹ / ρ) ≤ Z ^ (k + 4) := by
  rw [div_div_eq_mul_div, div_inv_eq_mul]
  have w019127 : 0 ≤ Z := by linarith
  have a1 : Z * ρ ≤ Z * Z := mul_le_mul_of_nonneg_left w064593 w019127
  have a2 : Z * ρ * (24 * (w809109 + 1)) ≤ Z * Z * (24 * (Z + 1)) :=
    mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have a3 : Z * Z * (24 * (Z + 1)) ≤ Z ^ 4 := by
    have : (0 : ℝ) ≤ Z * Z - 24 * Z - 24 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg w019127 w019127) this]
  have hZc : 0 ≤ Z ^ k := by positivity
  calc Z * ρ * (24 * (w809109 + 1) * Z ^ k) = Z * ρ * (24 * (w809109 + 1)) * Z ^ k := by ring
    _ ≤ Z ^ 4 * Z ^ k := mul_le_mul_of_nonneg_right (a2.trans a3) hZc
    _ = Z ^ (k + 4) := by ring

theorem w804391 {Z ρ L₁ : ℝ} {k : ℕ} (w512847 : 100 ≤ Z) (hk : 21 * ((k : ℝ) + 9) ≤ Z) (w401770 : 0 ≤ ρ)
    (w064593 : ρ ≤ Z) (hL₁ : L₁ ≤ ((k : ℝ) + 4) * Z) (w609993 : 0 ≤ L₁) :
    ρ * (20 * Z * (1 + L₁)) + 1 + 1 ≤ Z ^ 4 := by
  have w019127 : 0 ≤ Z := by linarith
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a1 : 1 + L₁ ≤ ((k : ℝ) + 5) * Z := by nlinarith
  have a2 : 20 * Z * (1 + L₁) ≤ 20 * Z * (((k : ℝ) + 5) * Z) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : ρ * (20 * Z * (1 + L₁)) ≤ Z * (20 * Z * (((k : ℝ) + 5) * Z)) :=
    mul_le_mul w064593 a2 (by positivity) w019127
  have w934531 : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith)
  have w747348 : Z * (20 * Z * (((k : ℝ) + 5) * Z)) = 20 * ((k : ℝ) + 5) * Z ^ 3 := by ring
  have w583709 : 21 * ((k : ℝ) + 5) * Z ^ 3 ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w462446 : (2 : ℝ) ≤ ((k : ℝ) + 5) * Z ^ 3 := by nlinarith
  have w810668 : Z ^ 4 = Z * Z ^ 3 := by ring
  linarith

theorem w230753 {N Z x w809109 δ e : ℝ} {k j : ℕ} (w595136 : 0 < N) (hN : N ≤ Z ^ 4) (w512847 : 100 ≤ Z)
    (hx1 : 1 ≤ x) (w859824 : x ≤ Z) (w628739 : 0 ≤ w809109) (w208064 : w809109 ≤ Z) (he : e = (24 * (w809109 + 1) * Z ^ k)⁻¹)
    (w346438 : (x * (1 + Real.exp (Z ^ j)))⁻¹ ≤ δ) (hδ1 : δ ≤ 1) :
    Real.log (2 * N / min δ e) ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by
  have w019127 : 0 ≤ Z := by linarith
  have w081952 : 1 ≤ Z := by linarith
  have hE : 0 ≤ Z ^ j := by positivity
  have hW : 0 < 24 * (w809109 + 1) * Z ^ k := by positivity
  have w022898 : 0 < e := by rw [he]; positivity
  have w687124 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have : 1 ≤ Z ^ k := one_le_pow₀ w081952
    nlinarith
  have w082940 : 0 < δ := lt_of_lt_of_le (by positivity) w346438
  have w849748 : δ * e ≤ min δ e :=
    le_min (mul_le_of_le_one_right w082940.le w687124) (mul_le_of_le_one_left w022898.le hδ1)
  have w108570 : δ⁻¹ ≤ x * (1 + Real.exp (Z ^ j)) := inv_le_of_inv_le₀ (by positivity) w346438
  have c1 : 2 * N / min δ e ≤ 2 * N / (δ * e) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos w082940 w022898) w849748
  have c2 : 2 * N / (δ * e) = 2 * N * (24 * (w809109 + 1) * Z ^ k) * δ⁻¹ := by
    rw [he]
    field_simp
  have w915672 : 2 * N * (24 * (w809109 + 1) * Z ^ k) ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) := by
    have : 0 ≤ Z ^ k := by positivity
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have w905775 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ Z ^ (k + 7) := by
    have d1 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z :=
      mul_le_mul_of_nonneg_left w859824 (by positivity)
    have d2 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z = 48 * (Z + 1) * (Z ^ 5 * Z ^ k) := by ring
    have d3 : Z ^ (k + 7) = Z ^ 2 * (Z ^ 5 * Z ^ k) := by ring
    have w485701 : 48 * (Z + 1) ≤ Z ^ 2 := by nlinarith
    have w531433 : 0 ≤ Z ^ 5 * Z ^ k := by positivity
    have w644158 := mul_le_mul_of_nonneg_right w485701 w531433
    rw [d2] at d1
    rw [d3]
    linarith
  have w383179 : 2 * N / min δ e ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := by
    refine c1.trans (c2.le.trans ?_)
    have p1 : 0 ≤ 2 * N * (24 * (w809109 + 1) * Z ^ k) := by positivity
    calc 2 * N * (24 * (w809109 + 1) * Z ^ k) * δ⁻¹
        ≤ 2 * N * (24 * (w809109 + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) := mul_le_mul_of_nonneg_left w108570 p1
      _ ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) :=
          mul_le_mul_of_nonneg_right w915672 (by positivity)
      _ = 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x * (1 + Real.exp (Z ^ j)) := by ring
      _ ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := mul_le_mul_of_nonneg_right w905775 (by positivity)
  have hpos : 0 < 2 * N / min δ e := div_pos (by linarith) (lt_min w082940 w022898)
  calc Real.log (2 * N / min δ e) ≤ Real.log (Z ^ (k + 7) * (1 + Real.exp (Z ^ j))) := Real.log_le_log hpos w383179
    _ = Real.log (Z ^ (k + 7)) + Real.log (1 + Real.exp (Z ^ j)) := Real.log_mul (by positivity) (by positivity)
    _ ≤ ((k + 7 : ℕ) : ℝ) * Z + (Z ^ j + 1) := by
        have f1 := w789698 (k := k + 7) (by positivity) w081952 le_rfl
        have f2 := w312403 hE
        linarith
    _ = ((k : ℝ) + 7) * Z + Z ^ j + 1 := by push_cast; ring

theorem v050269 {Z x w809109 ρ N ℓ h : ℝ} {k j : ℕ} (w512847 : 100 ≤ Z) (hx1 : 1 ≤ x) (w859824 : x ≤ Z) (w628739 : 0 ≤ w809109)
    (w208064 : w809109 ≤ Z) (w401770 : 0 ≤ ρ) (w064593 : ρ ≤ Z) (w595136 : 0 ≤ N) (hN : N ≤ Z ^ 4)
    (hℓ : ℓ ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1) (hk : 21 * ((k : ℝ) + 9) ≤ Z)
    (hh : Z ^ (10 * (k + j) + 100) ≤ h) :
    ρ * (w809109 * (Z + 1)) + 0 + 2 * w809109 * N * ℓ ≤ h / x := by
  have w019127 : 0 ≤ Z := by linarith
  have w081952 : 1 ≤ Z := by linarith
  have hxpos : 0 < x := by linarith
  rw [le_div_iff₀ hxpos]
  have hP1 : 1 ≤ Z ^ j := one_le_pow₀ w081952
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have g1 : ρ * (w809109 * (Z + 1)) ≤ Z * (Z * (2 * Z)) :=
    mul_le_mul w064593 (mul_le_mul w208064 (by linarith) (by linarith) w019127) (by positivity) w019127
  have g2 : 2 * w809109 * N ≤ 2 * Z * Z ^ 4 := by
    have := mul_le_mul w208064 hN w595136 w019127
    linarith
  have hU : 0 ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by positivity
  have w731638 : 2 * w809109 * N * ℓ ≤ 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) :=
    (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans (mul_le_mul_of_nonneg_right g2 hU)
  have hW : 1 ≤ Z * Z ^ j := one_le_mul_of_one_le_of_one_le w081952 hP1
  have w969539 : ((k : ℝ) + 7) * Z + Z ^ j + 1 ≤ ((k : ℝ) + 9) * (Z * Z ^ j) := by
    have u1 : Z ≤ Z * Z ^ j := le_mul_of_one_le_right w019127 hP1
    have w780697 : Z ^ j ≤ Z * Z ^ j := le_mul_of_one_le_left (by positivity) w081952
    have w991243 : ((k : ℝ) + 7) * Z ≤ ((k : ℝ) + 7) * (Z * Z ^ j) := mul_le_mul_of_nonneg_left u1 (by positivity)
    nlinarith
  have w120277 : Z * (Z * (2 * Z)) ≤ 2 * Z ^ 5 * (Z * Z ^ j) := by
    have v1 : Z * (Z * (2 * Z)) = 2 * Z ^ 3 := by ring
    have v2 : Z ^ 3 ≤ Z ^ 5 := pow_le_pow_right₀ w081952 (by norm_num)
    have v3 : Z ^ 5 ≤ Z ^ 5 * (Z * Z ^ j) := le_mul_of_one_le_right (by positivity) hW
    rw [v1]
    linarith
  have w393090 : 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) ≤ 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) := by
    have w247127 : 2 * Z * Z ^ 4 = 2 * Z ^ 5 := by ring
    rw [w247127]
    exact mul_le_mul_of_nonneg_left w969539 (by positivity)
  have w002667 : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) ≤ Z ^ 7 * Z ^ j := by
    have w586233 : Z ^ 7 * Z ^ j = Z * (Z ^ 5 * (Z * Z ^ j)) := by ring
    have w734877 : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) =
        (2 * ((k : ℝ) + 10)) * (Z ^ 5 * (Z * Z ^ j)) := by ring
    rw [w586233, w734877]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w817409 : Z ^ 7 * Z ^ j * x ≤ h := by
    have w456038 : Z ^ 7 * Z ^ j * x ≤ Z ^ 7 * Z ^ j * Z := mul_le_mul_of_nonneg_left w859824 (by positivity)
    have w475049 : Z ^ 7 * Z ^ j * Z = Z ^ (j + 8) := by ring
    have w303567 : Z ^ (j + 8) ≤ Z ^ (10 * (k + j) + 100) := pow_le_pow_right₀ w081952 (by omega)
    linarith
  have hsum : ρ * (w809109 * (Z + 1)) + 0 + 2 * w809109 * N * ℓ ≤ Z ^ 7 * Z ^ j := by linarith
  exact (mul_le_mul_of_nonneg_right hsum hxpos.le).trans w817409

theorem v591684 {w809109 T e δ' : ℝ} (w628739 : 0 ≤ w809109) (hT : 0 < T) (he : e = (24 * (w809109 + 1) * T)⁻¹) (w739225 : δ' ≤ e) :
    4 * (w809109 + 1) * (e + 0 + 5 * δ') ≤ T⁻¹ := by
  have h1 : 24 * (w809109 + 1) * e = T⁻¹ := by
    rw [he]
    field_simp
  have h2 : 0 ≤ 4 * (w809109 + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : e + 0 + 5 * δ' ≤ 6 * e) h2
  linarith

end w558038

theorem w857119 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ {Γ : Type} [Fintype Γ] (V : w131897 → Γ), w369767 V → Real.log (Fintype.card Γ) ≤ R.Z →
    ∀ ρ : ℝ≥0, 1 ≤ ρ → (ρ : ℝ) ≤ R.Z → ∀ δ : ℝ, (w231743.x * (1 + Real.exp (R.Z ^ w066321)))⁻¹ ≤ δ → δ ≤ 1 →
    ∃ y : w231743.w.W.M.F, w231743.w.IsRat y (R.Z ^ 20) (w231743.h / w231743.x) ∧ w225675 (w962033 y) ≤ δ ∧
      dist y (ρ • w851296 w231743.w.W V) ≤ (R.sc'.T)⁻¹ := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ⟨max 1 (21 * ((w908345 : ℝ) + 9)), ?_⟩⟩
  intro w231743 R hx Γ _ V hV hVc ρ w653026 w064593 δ w346438 hδ1
  have hx1 : 1 ≤ w231743.x := le_trans (le_max_left _ _) hx
  have hxc : 21 * ((w908345 : ℝ) + 9) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have w610489 : 100 ≤ R.Z := R.w472339
  have w081952 : 1 ≤ R.Z := by linarith
  have w859824 : w231743.x ≤ R.Z := by
    have h1 := R.w357577
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le)
    have hxa : w231743.x ≤ w231743.x ^ (4 * (a + 30)) := by
      calc w231743.x = w231743.x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.w128842])
    have hpos : 0 ≤ w231743.x ^ (4 * (a + 30)) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hq hpos
    linarith
  have w251034 : 21 * ((w908345 : ℝ) + 9) ≤ R.Z := hxc.trans w859824
  have w387251 : 100 ≤ w231743.w.w809109 := w231743.w.w949725.hundred
  have w628739 : 0 ≤ w231743.w.w809109 := by linarith
  have w208064 : w231743.w.w809109 ≤ R.Z := by
    have : w231743.w.w809109 ≤ w231743.w.w809109 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    exact this.trans R.w490487
  have hT : R.sc'.T = R.Z ^ w908345 := R.w120267
  have w735590 : 0 < R.sc'.T := by rw [hT]; positivity
  have w168213 : (1 : ℝ) ≤ ρ := by exact_mod_cast w653026
  have w083854 : (0 : ℝ) < ρ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (24 * (w231743.w.w809109 + 1) * R.sc'.T)⁻¹ := ⟨_, rfl⟩
  have w112515 : e = (24 * (w231743.w.w809109 + 1) * R.Z ^ w908345)⁻¹ := by rw [he, hT]
  have w022898 : 0 < e := by rw [he]; positivity
  have w687124 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have w777271 : 1 ≤ 24 * (w231743.w.w809109 + 1) := by linarith
    have w857782 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ w081952
    exact one_le_mul_of_one_le_of_one_le w777271 w857782
  obtain ⟨δ₁, hδ₁⟩ : ∃ d : ℝ, d = e / ρ := ⟨_, rfl⟩
  have w993612 : 0 < δ₁ := by rw [hδ₁]; exact div_pos w022898 w083854
  have w344607 : δ₁ ≤ 1 := by
    rw [hδ₁]
    exact (div_le_self w022898.le w168213).trans w687124
  have hH : w357961.w080701.H V ≤ R.Z ^ 2 := by
    rw [w883580.w293663 hV]
    have : R.Z ≤ R.Z ^ 2 := by
      calc R.Z = R.Z ^ 1 := (pow_one _).symm
        _ ≤ R.Z ^ 2 := pow_le_pow_right₀ w081952 (by norm_num)
    linarith
  obtain ⟨y₁, hy₁, hd₁, -⟩ := w883580.Field.v690086.w254753 w231743.w hV.1 w081952 w993612 w344607 hH
  have w807015 : R.Z / δ₁ ≤ R.Z ^ (w908345 + 4) := by
    rw [hδ₁, w112515]
    exact w558038.w611502 w610489 w064593 w628739 w208064
  have hL₁ : Real.log (R.Z / δ₁) ≤ ((w908345 : ℝ) + 4) * R.Z := by
    have := w558038.w789698 (div_pos (by linarith) w993612) w081952 w807015
    push_cast at this
    linarith
  have w609993 : 0 ≤ Real.log (R.Z / δ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ w993612]
    linarith
  generalize Real.log (R.Z / δ₁) = L₁ at hy₁ hL₁ w609993
  have hy₂ := hy₁.smul ρ
  have hd₂ : dist (ρ • y₁) (ρ • w851296 w231743.w.W V) ≤ e := by
    rw [w903466.v039638]
    calc (ρ : ℝ) * dist y₁ (w851296 w231743.w.W V) ≤ ρ * δ₁ := mul_le_mul_of_nonneg_left hd₁ ρ.2
      _ = e := by rw [hδ₁]; field_simp
  have hR1 : 1 ≤ (ρ : ℝ) * (20 * R.Z * (1 + L₁)) := by
    have w739633 : 20 * R.Z ≤ 20 * R.Z * (1 + L₁) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le w168213 (by linarith)
  have w082940 : 0 < δ := lt_of_lt_of_le (by positivity) w346438
  have w164701 : 0 < min δ e := lt_min w082940 w022898
  have w714458 : min δ e ≤ 1 / 4 := by
    have : e ≤ 1 / 4 := by
      rw [he]
      have w857782 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ w081952
      have h4 : 4 ≤ 24 * (w231743.w.w809109 + 1) * R.sc'.T := by
        have : 4 ≤ 24 * (w231743.w.w809109 + 1) := by linarith
        calc (4 : ℝ) ≤ 24 * (w231743.w.w809109 + 1) := this
          _ ≤ 24 * (w231743.w.w809109 + 1) * R.sc'.T := le_mul_of_one_le_right (by linarith) w857782
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    exact (min_le_right _ _).trans this
  have hN : w521195 ((ρ • w851296 w231743.w.W V) ⊞₂ (0 : w231743.w.W.M.F)) := by
    rw [w903466.w360789]
    exact (w386961 hV.1).smul ρ
  have hz : w231743.w.IsRat (0 : w231743.w.W.M.F) 1 0 := (Ext.IsRat.v665726 : w231743.w.IsRat 0 0 0).mono zero_le_one le_rfl
  obtain ⟨u, hu, hu0, hud⟩ :=
    w320243 w231743.w hy₂ hz hR1 le_rfl hN hd₂ (dist_self _).le w164701 w714458
  rw [w903466.w360789] at hud
  have w880662 := w558038.w804391 w610489 w251034 w083854.le w064593 hL₁ w609993
  have w595136 : 0 < (ρ : ℝ) * (20 * R.Z * (1 + L₁)) + 1 + 1 := by linarith
  have hL₂ := w558038.w230753 w595136 w880662 w610489 hx1 w859824 w628739 w208064 w112515 w346438 hδ1
  refine ⟨u, hu.mono ?_ ?_, hu0.trans (min_le_left _ _), hud.trans ?_⟩
  · have g1 := mul_le_mul w208064 w880662 w595136.le (by linarith : (0 : ℝ) ≤ R.Z)
    have g2 : R.Z * R.Z ^ 4 ≤ R.Z ^ 20 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ w081952 (by norm_num)
    linarith
  · exact w558038.v050269 w610489 hx1 w859824 w628739 w208064 w083854.le w064593 w595136.le w880662 hL₂ w251034 R.w723118
  · exact w558038.v591684 w628739 w735590 he (min_le_right _ _)

end w535383

end w920300
