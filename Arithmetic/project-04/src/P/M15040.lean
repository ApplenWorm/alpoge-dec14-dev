module
public import P.M98431
public import P.M06402
public import P.M88552
public import P.M61066
public import P.M22388
public import P.M94826
public import P.M56614
public import P.M46492
public import P.M73226
public import P.M24905

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w800840 {d : ℕ} (hd : 1 ≤ d) {D κ c h : ℝ} (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (hc : 0 ≤ c) (hh : 0 ≤ h) {p : ℕ} (hprime : p.Prime)
    (hp : w085345 d D κ c < p) (hH : h + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)) :
    ¬ (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * w484341 d D h * (h + log p ^ 3) := by
  intro hF
  obtain ⟨-, -, -, w657095⟩ := w693460 hd hD hκ₁ hκ hc hp
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := w080235 hprime hη₁ w657095
  have hY : 1 ≤ ((1 + c) / (1 - 5 * κ / 6)) ^ 2 :=
    one_le_pow₀ ((one_le_div hη).2 (by linarith))
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w882375 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hd₁ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hX' : (d : ℝ) ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    calc (d : ℝ) = d * 1 * 1 * 1 := by ring
      _ ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by gcongr
  have hX : 10 ^ 50 * (d : ℝ) ≤
      10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    nlinarith
  have w910240 := w752576 hd hD hc hη hη₁ hh hL hH
  have w328243 := w655154 hd hX (p := p) hp
  linarith

theorem w934489 (hC : w607880) : w249816 := by
  intro F _ _ κ c hκ₁ hκ hc habc j p hp w657095 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := w080235 hp hη₁ w657095
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := w054525 (F := F) 1728
        push_cast at h
        rw [h]
    have w376869 := w305711
    rw [le_div_iff₀ hη]
    have w004267 : (ht j + 1) * (1 - 5 * κ / 6) ≤ 9 := by nlinarith
    nlinarith
  · obtain ⟨w095346, hj₁⟩ := not_or.1 hj
    have hM : 0 < ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hw := w156318 j p ⌈8 / (1 - 5 * κ / 6)⌉₊
    have hS' := w242116 hη hh (by linarith) w657095 hS
    have w060301 := w639643 hκ₁ hκ
    have hinv : (0 : ℝ) ≤ 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) := by positivity
    have h2 : (2 : ℝ) / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) =
        2 * (1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ)) := by ring
    have hε : 0 < (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
    have hmono : 5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4 ≤
        5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) := by
      rw [h2]
      linarith
    have hlt : κ * (5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4) < 1 := by
      calc _ ≤ κ * (5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) :=
            mul_le_mul_of_nonneg_left hmono (by linarith)
        _ ≤ 1 - 3 * (1 - 5 * κ / 6) / 5 := w060301
        _ < 1 := by linarith
    have hb := hC F κ c habc (by linarith) j (6 * p) ⌈8 / (1 - 5 * κ / 6)⌉₊
      ((1 - 5 * κ / 6) / 10 ^ 4)
      w095346 hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) hM (hw.trans hS') hlt
    exact w084178 hκ₁ hκ hc hL hb

private lemma w576428 (hR : w054014) {F : Type} [Field F] [NumberField F]
    {κ c : ℝ} (habc : w897408 F κ c) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (j j' : F) {p M : ℕ}
    (hp : p.Prime) (hM : 1 ≤ M) :
    ht j ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j + w496085 M p j j' +
      w235342 {v : HeightOneSpectrum (𝓞 F) | w698702 v j' ≤ -(M : ℤ)} + 2 * log 1728) + c +
        log 1728 := by
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have hP : 0 ≤ w496085 M p j j' :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hQ : 0 ≤ w235342 {v : HeightOneSpectrum (𝓞 F) | w698702 v j' ≤ -(M : ℤ)} :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have w911673 : 0 ≤ log ((6 * p : ℕ) : ℝ) := log_natCast_nonneg _
  have hl : 0 ≤ log (1728 : ℝ) := log_nonneg (by norm_num)
  have w931902 : (0 : ℝ) ≤ 5 / 6 + 1 / (M : ℝ) := by positivity
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := w054525 (F := F) 1728
        push_cast at h
        rw [h]
    have : 0 ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        w496085 M p j j' +
          w235342 {v : HeightOneSpectrum (𝓞 F) | w698702 v j' ≤ -(M : ℤ)} + 2 * log 1728) := by
      have := mul_nonneg w931902 hh
      positivity
    linarith
  · obtain ⟨w095346, hj₁⟩ := not_or.1 hj
    have w157548 := w195077 j 1728 (by norm_num)
    push_cast at w157548
    have hx₀ : j / 1728 ≠ 0 := div_ne_zero w095346 (by norm_num)
    have hx₁ : j / 1728 ≠ 1 := fun h ↦ hj₁ ((div_eq_one_iff_eq (by norm_num)).1 h)
    have ha := habc (j / 1728) hx₀ hx₁
    have hr := hR F j (6 * p) M w095346 hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) (by omega)
    have hw := w298267 j j' p M hM
    have : w647290 (j / 1728) ≤ log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        w496085 M p j j' +
          w235342 {v : HeightOneSpectrum (𝓞 F) | w698702 v j' ≤ -(M : ℤ)} +
          2 * log 1728 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hκ]

theorem w357482 (hR : w054014) : w217311 := by
  intro F _ _ κ c hκ₁ hκ hc habc j₁ j₂ p hp w657095 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := w080235 hp hη₁ w657095
  have hh₁ : 0 ≤ ht j₁ := div_nonneg (Height.zero_le_logHeight₁ j₁) (Nat.cast_nonneg _)
  have hh₂ : 0 ≤ ht j₂ := div_nonneg (Height.zero_le_logHeight₁ j₂) (Nat.cast_nonneg _)
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hP := w242116 hη (add_nonneg hh₁ hh₂) (by linarith) w657095 hS
  have hb₁ := w576428 hR habc (by linarith) hc j₁ j₂ hp hM
  have hb₂ := w576428 hR habc (by linarith) hc j₂ j₁ hp hM
  rw [w200393] at hb₂
  exact w909735 hκ₁ hκ hc hL hh₁ hh₂ hP (w954704 j₁ hM)
    (w954704 j₂ hM) hb₁ hb₂

private lemma w857017 (F : Type) [Field F] [NumberField F] :
    1 ≤ finrank ℚ F ∧ (1 : ℝ) ≤ |(discr F : ℝ)| := by
  refine ⟨Module.finrank_pos, ?_⟩
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem w640829 : w543919 := by
  intro hH hS w617340 F _ _ κ c hκ₁ hκ hc habc W σ p hΔ w672386 hp hp'
  by_contra w619423
  obtain ⟨hd, hD⟩ := w857017 F
  obtain ⟨-, w850987, hM2, w657095⟩ := w693460 hd hD hκ₁ hκ hc hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have w774704 := hH F κ c hκ₁ hκ hc habc (w420111 W) p hp w657095
    (hS F W σ p _ hΔ w672386 hp w850987 hM hM2 w619423)
  have hh : 0 ≤ ht (w420111 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + c) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  exact w800840 hd hD hκ₁ hκ hc hh hp hp' (by linarith) (w617340 F W σ p hΔ w672386 hp w619423)

theorem w444306 : w484985 := by
  intro w886819 w807590 w095606 w767865 w859525 w668883 F _ _ κ c hκ₁ hκ hc habc W₁ W₂ p hΔ₁ w214667 hp hp' hcong
  obtain ⟨hd, hD⟩ := w857017 F
  obtain ⟨w550075, w850987, hM2, w657095⟩ := w693460 hd hD hκ₁ hκ hc hp'
  by_cases hnl : w169197 W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have w774704 := w767865 F κ c hκ₁ hκ hc habc (w420111 W₁) (w420111 W₂) p hp w657095
      (w095606 F W₁ W₂ p _ hΔ₁ w214667 hnl hp w850987 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (w420111 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (w420111 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    exact w800840 hd hD hκ₁ hκ hc (add_nonneg hh₁ hh₂) hp hp' (by linarith)
      (w807590 F W₁ W₂ p _ hΔ₁ w214667 hnl hp hcong rfl)
  · exact w668883 F W₁ W₂ hΔ₁ w214667 (w859525 F W₁ W₂ p hΔ₁ w214667 hp w550075 hcong hnl fun w672386 ↦
      w886819 F κ c hκ₁ hκ hc habc W₁ (Classical.arbitrary _) p hΔ₁ (w672386 _) hp hp')

end w387988
