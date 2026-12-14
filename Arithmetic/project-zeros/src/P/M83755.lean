module
public import P.M23067
public import P.M61051
public import P.M31082
public import P.M48199
public import P.M72247

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w142571

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w575884 {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (st α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    v542217 (w889322.v361912 fun α => (J α).tow223076.tow889322) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * (sc.e + 1 / S)) := by
  intro X hX
  have w111153 : ∀ α, w369767 fun o => X o α := w883580.w644756 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have w736210 : 0 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  have he0 : 0 ≤ sc.e := sc.w126749.le
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.v090508 x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * sc.e + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have w424931 : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), w305512]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, w305512]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, w360789]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have w350689 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have w091931 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have w877478 := hinv ((b : ℝ) - 1) (by linarith)
    have w906192 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have w828066 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have w533920 : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have w674354 : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have w287275 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := w920300.w502244.w658928.w275606 (w := w) sc.ω hS w533920 hRb w674354 w287275 hΛ hxa hyb
    refine w883580.w178017.v090508.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have w854993 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := w134641 (r := rel) hbase w424931 (s := Finset.univ) (u := fun α => (J α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (J α).tow223076.approx _ (w111153 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.v090508 (w381257 Finset.univ fun α => (J α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.v665726 w.w727006, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine w883580.w178017.v090508.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * sc.e + ((N : ℝ) - 1) / S ≤ N * (sc.e + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith

theorem w614177 {T G h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (w112154 : T ^ 4000 ≤ h)
    (hG : (h * T) ^ 4000 ≤ G) : (10 : ℝ) ^ 9 ≤ T ∧ T ^ 2 ≤ h ∧ T ≤ h ∧ 10 ^ 6 * T ^ 3 ≤ G := by
  have w102513 : (10 : ℝ) ^ 9 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) w102513
  have w404670 : (0 : ℝ) < T := by linarith only [w857782]
  refine ⟨w102513, le_trans (pow_le_pow_right₀ w857782 (by norm_num)) w112154,
    le_trans (le_self_pow₀ w857782 (by norm_num)) w112154, ?_⟩
  have h1 : T ^ 10 ≤ h * T :=
    calc T ^ 10 ≤ T ^ 4000 * T := by rw [← pow_succ]; exact pow_le_pow_right₀ w857782 (by norm_num)
      _ ≤ h * T := mul_le_mul_of_nonneg_right w112154 w404670.le
  have h2 : (1 : ℝ) ≤ h * T := le_trans (one_le_pow₀ w857782) h1
  have w833019 : T ^ 10 ≤ G := le_trans h1 (le_trans (le_self_pow₀ h2 (by norm_num)) hG)
  have h7 : (10 : ℝ) ^ 6 ≤ T ^ 7 :=
    le_trans (by norm_num) (le_trans w102513 (le_self_pow₀ w857782 (by norm_num)))
  calc 10 ^ 6 * T ^ 3 ≤ T ^ 7 * T ^ 3 := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = T ^ 10 := by ring
    _ ≤ G := w833019

theorem w054082 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    0 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 100 : ℝ) = (T ^ (1 / 1000 : ℝ)) ^ 10 ∧ T ^ (1 / 1000 : ℝ) ≤ T ∧
      2 * (T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 10 := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < T := by linarith only [w857782]
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have hu2 : (2 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have w462571 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
    have h1 : (T ^ (1 / 1000 : ℝ)) ^ 1000 < (2 : ℝ) ^ 1000 := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    have h2 : (2 : ℝ) ^ 1000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : T < 2 ^ 1000 := w462571 ▸ h1
    exact absurd (h2.trans hT) (not_le.mpr h3)
  refine ⟨hu0, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  · calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one _
  · set u := T ^ (1 / 1000 : ℝ)
    have w376869 : (2 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu2 8
    have w754179 : u ^ 10 = (u * u) * u ^ 8 := by ring
    have h0 : 0 ≤ u * u := mul_nonneg hu0 hu0
    rw [w754179]
    nlinarith only [w376869, h0]


theorem w830655 {T G M ρ L : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (w743664 : T ≤ G) (w646646 : 0 ≤ M) (w463283 : M ≤ T) (w653026 : 1 ≤ ρ) (w313956 : ρ ≤ T) (w262360 : 0 ≤ L)
    (hL : L ≤ 3 * G) :
    M * (G + 1) ≤ G ^ 2 ∧ M * (G + 1) ≤ G ^ 3 ∧
    ρ * (M * (G + 1)) + 20 * (ρ + 1) * T * (1 + L) + ρ + 3 ≤ G ^ 2 ∧
    M * (G + 1) + 40 * T * (1 + L) + 4 ≤ G ^ 2 ∧ 20 * T * (1 + L) + 1 ≤ G ^ 2 := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have w404670 : (0 : ℝ) < T := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w736210 : (0 : ℝ) < G := by linarith
  have w828013 : T ≤ T ^ 3 := le_self_pow₀ w857782 (by norm_num)
  have w414016 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ w857782 (by norm_num)
  have w944431 : T ≤ T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w210534 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have w986034 : 163 * T ^ 2 ≤ G := by linarith
  have w999533 : 2 * T ≤ G := by linarith
  have w633919 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w535055 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ w417284 (by norm_num)
  have w218557 : T ≤ T * G := le_mul_of_one_le_right w404670.le w417284
  have w030410 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right w463283 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hM2 : M * (G + 1) ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right w999533 w736210.le
    linarith
  have w560602 : 163 * T ^ 2 * G ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right w986034 w736210.le
    linarith
  have w531508 : T * G ≤ T ^ 2 * G := mul_le_mul_of_nonneg_right w944431 w736210.le
  have w002358 : T ≤ T * G := le_mul_of_one_le_right w404670.le w417284
  have a3 : 4 * T ≤ T ^ 2 * G := by
    have : 4 ≤ T := by linarith
    have h4 := mul_le_mul_of_nonneg_right this w404670.le
    have h5 : T * T = T ^ 2 := by ring
    have w911673 : T ^ 2 ≤ T ^ 2 * G := le_mul_of_one_le_right (by positivity) w417284
    linarith
  refine ⟨hM2, hM2.trans w535055, ?_, ?_, ?_⟩
  · have a1 : ρ * (M * (G + 1)) ≤ T * (2 * T * G) :=
      mul_le_mul w313956 w030410 (by positivity) w404670.le
    have a2 : 20 * (ρ + 1) * T * (1 + L) ≤ 20 * (2 * T) * T * (4 * G) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ w404670.le
      linarith
    have e1 : T * (2 * T * G) = 2 * (T ^ 2 * G) := by ring
    have e2 : 20 * (2 * T) * T * (4 * G) = 160 * (T ^ 2 * G) := by ring
    linarith
  · have a2 : 40 * T * (1 + L) ≤ 40 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 40 * T * (4 * G) = 160 * (T * G) := by ring
    linarith
  · have a2 : 20 * T * (1 + L) ≤ 20 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 20 * T * (4 * G) = 80 * (T * G) := by ring
    linarith

theorem w168126 {T G M ρ K : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (w743664 : T ≤ G) (w646646 : 0 ≤ M) (w463283 : M ≤ T) (w653026 : 1 ≤ ρ) (w313956 : ρ ≤ T)
    (hK : K = 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3)) :
    0 ≤ K ∧ M * (G + K) ≤ G ^ 3 ∧
    ρ * (M * (G + K)) + (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ G ^ 20 / 10 ^ 9 := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have w404670 : (0 : ℝ) < T := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w736210 : (0 : ℝ) < G := by linarith
  have w828013 : T ≤ T ^ 3 := le_self_pow₀ w857782 (by norm_num)
  have w414016 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ w857782 (by norm_num)
  have w944431 : T ≤ T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w210534 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have w986034 : 163 * T ^ 2 ≤ G := by linarith
  have w999533 : 2 * T ≤ G := by linarith
  have w633919 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w535055 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ w417284 (by norm_num)
  have w817782 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos w736210).trans (by linarith)
  have w930318 : Real.log (G ^ 3) ≤ 3 * G := by rw [Real.log_pow]; push_cast; linarith
  have w179667 : 0 ≤ Real.log (G ^ 3) := Real.log_nonneg (one_le_pow₀ w417284)
  have w002358 : T ≤ T * G := le_mul_of_one_le_right w404670.le w417284
  have w030410 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right w463283 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) w179667
  have w182131 : K ≤ 9 * 10 ^ 4 * T * G ^ 2 := by
    have h1 : M * (G + 1) + 1 ≤ 3 * T * G := by linarith
    rw [hK]
    calc 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3) ≤ 10 ^ 4 * (3 * T * G) * (3 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) w930318 w179667 (by positivity)
      _ = 9 * 10 ^ 4 * T * G ^ 2 := by ring
  have w660889 : T * G ≤ T ^ 2 * G ^ 2 := by
    have := mul_le_mul w944431 w633919 (by positivity) (by positivity)
    have e : T ^ 2 * G ^ 2 = T ^ 2 * G ^ 2 := rfl
    linarith
  have w423391 : M * (G + K) ≤ 10 ^ 5 * T ^ 2 * G ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right w463283 (show (0 : ℝ) ≤ G + K by linarith)
    have h2 : T * K ≤ T * (9 * 10 ^ 4 * T * G ^ 2) := mul_le_mul_of_nonneg_left w182131 w404670.le
    have e1 : T * (G + K) = T * G + T * K := by ring
    have e2 : T * (9 * 10 ^ 4 * T * G ^ 2) = 9 * 10 ^ 4 * (T ^ 2 * G ^ 2) := by ring
    have w694113 : 10 ^ 5 * T ^ 2 * G ^ 2 = 10 ^ 5 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have w658397 : 10 ^ 5 * T ^ 2 ≤ G := by linarith
  refine ⟨hK0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right w658397 (show (0 : ℝ) ≤ G ^ 2 by positivity)
    have h3 : G * G ^ 2 = G ^ 3 := by ring
    linarith
  · have w747348 : ρ * (M * (G + K)) ≤ G ^ 3 := by
      have h1 := mul_le_mul w313956 w423391 (by positivity) w404670.le
      have h2 := mul_le_mul_of_nonneg_right w210534 (show (0 : ℝ) ≤ G ^ 2 by positivity)
      have h3 : T * (10 ^ 5 * T ^ 2 * G ^ 2) = 10 ^ 5 * T ^ 3 * G ^ 2 := by ring
      have h4 : G * G ^ 2 = G ^ 3 := by ring
      linarith
    have w496136 : Real.log (G ^ 20) ≤ 20 * G := by rw [Real.log_pow]; push_cast; linarith
    have w730735 : 0 ≤ Real.log (G ^ 20) := Real.log_nonneg (one_le_pow₀ w417284)
    have w583709 : (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ (4 * G) * G ^ 12 * (20 * G) := by
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) w496136 w730735
        (by positivity)
    have w462446 : (4 * G) * G ^ 12 * (20 * G) = 80 * G ^ 14 := by ring
    have w810668 : G ^ 3 ≤ G ^ 14 := pow_le_pow_right₀ w417284 (by norm_num)
    have w623347 : 81 * 10 ^ 9 ≤ G ^ 6 := by
      have w147580 : (10 : ℝ) ^ 15 ≤ G := by linarith
      have := le_self_pow₀ w417284 (show 6 ≠ 0 by norm_num)
      linarith
    have w355749 : 81 * 10 ^ 9 * G ^ 14 ≤ G ^ 20 := by
      have w739633 : G ^ 20 = G ^ 6 * G ^ 14 := by ring
      rw [w739633]
      exact mul_le_mul_of_nonneg_right w623347 (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith

theorem w834721 {T G M e : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (w743664 : T ≤ G) (w463283 : M ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹) :
    M * (e + 1 / G ^ 3) + 6 * (1 / G ^ 2) ≤ 3 * (1 / T) ∧ 3 * (1 / G ^ 2) ≤ 3 * (1 / T) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have w404670 : (0 : ℝ) < T := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w736210 : (0 : ℝ) < G := by linarith
  have w828013 : T ≤ T ^ 3 := le_self_pow₀ w857782 (by norm_num)
  have w414016 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ w857782 (by norm_num)
  have w944431 : T ≤ T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w210534 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have w986034 : 163 * T ^ 2 ≤ G := by linarith
  have w999533 : 2 * T ≤ G := by linarith
  have w633919 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w535055 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ w417284 (by norm_num)
  have d1 : M * e ≤ 1 / T := by
    have h2 : T * (T ^ 2)⁻¹ = 1 / T := by field_simp
    calc M * e ≤ T * e := mul_le_mul_of_nonneg_right w463283 he0
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_left he w404670.le
      _ = 1 / T := h2
  have d2 : M * (1 / G ^ 3) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) w404670]
    have h1 := mul_le_mul_of_nonneg_right w463283 w404670.le
    have h2 : T * T = T ^ 2 := by ring
    have h3 : G ≤ G ^ 3 := le_self_pow₀ w417284 (by norm_num)
    linarith
  have d3 : 6 * (1 / G ^ 2) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) w404670]
    linarith
  have w485701 : 1 / G ^ 2 ≤ 1 / T := one_div_le_one_div_of_le w404670 (w743664.trans w633919)
  have e1 : M * (e + 1 / G ^ 3) = M * e + M * (1 / G ^ 3) := by ring
  constructor <;> linarith

end w920300.w142571
