module
public import P.M52190
public import P.M01786
public import P.M10356
public import P.M11065
public import P.M99927
public import P.M17259

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w816080.w722368 (sc : w816080) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra w713276
    have h1 := sc.ω.w654244
    rw [Finset.not_nonempty_iff_eq_empty.1 w713276, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.w899016 P hP) (sc.w694196 P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.w746105
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem w632221 {C : ℕ} (hC : ∀ (w : w178017) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ)
    (ω : v052466) (q : ℕ) [NeZero q], (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi →
    hi < 1.09 * lam → ω.v804745 (lam ^ C) Y → ω.v820467 Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ →
    Y ^ n * lam ^ C ≤ q → (q : ℝ) ≤ Real.exp T →
    Nonempty (w.w223076 ω q n (v108763 j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : w178017) (sc : w816080) (g : w566519) (hW : w386538 c sc g sc.T)
    (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) (w679150 : (q : ℝ) ≤ Real.exp sc.T)
    (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.w223076 sc.ω q sc.n (v108763 (j + 1) (g.w158275 i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨hK, w491383, hβ, hlo, hΛ, -, w223238, -⟩ := hW
  obtain ⟨h7, w108215, w517172⟩ := sc.w722368
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w814361 := g.w751549
  have hη := g.w890138
  have w772902 : C ≤ c := by nlinarith
  have w633647 : k * C ≤ c := by omega
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) hβ
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with w605702
  have w585435 : g.β ≤ lam := le_mul_of_one_le_right w814361.le (Real.one_le_exp (by positivity))
  have w438896 : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) w491383) w814361.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have w944431 : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ w857782 (by omega))
  have w143330 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w857782 w633647) (le_trans hβ w585435)
  have w746533 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) w438896 C) (pow_le_pow_right₀ w813904 w772902)
  have w354342 : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.w551512])
    have h2 := g.w551512
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [w605702, mul_assoc, ← Real.exp_add]; ring_nf
  have w740422 : 0 < lam := by positivity
  have w154330 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
    nlinarith [sc.w746105]
  have J := hC w (sc.T ^ k) w944431 sc.n (j + 1) lam lam (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans w517172 (le_self_pow₀ w857782 (by omega))) j.2 w143330 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right w740422 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans w746533 hlo) (sc.w694196 P hP).1, (sc.w694196 P hP).2⟩)
    (fun P hP => ⟨(w223238 P hP).1, le_trans (w223238 P hP).2 (by
      have w597482 : (0 : ℝ) ≤ ⌊sc.lo⌋₊ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ w597482
      have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
        rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 w633647)
      linarith)⟩)
    (le_trans w154330 (le_self_pow₀ w857782 (by omega)))
    (le_trans w746533 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left w746533 (by positivity)) hq)
    (le_trans w679150 (Real.exp_le_exp.2 (le_self_pow₀ w857782 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := w178017.w223076.mono w J le_rfl (mul_le_mul_of_nonneg_right w438896 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩


theorem w387257 {T X R₀ β w268332 K n : ℝ} (hT : 100 ≤ T) (hX : w268332 * T ^ 3 = X) (w236722 : 1 ≤ w268332) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + 2000 * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + w268332⁻¹ / 10 ≤ 7 / 10 * w268332⁻¹ ∧
    (K * n + 1) * X⁻¹ + w268332⁻¹ / 10 ≤ w268332⁻¹ := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have w966046 : 0 < X := by rw [← hX]; positivity
  have w598021 : X⁻¹ = w268332⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * w268332⁻¹ := by
    rw [w598021]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (w268332⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * w268332⁻¹ := by ring
      _ ≤ 1 / 50 * w268332⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have w463900 : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ β) (by linarith : (0:ℝ) ≤ T)) (by linarith : (0:ℝ) ≤ R₀)]
    have h2 : 2000 * N * S * Real.log (2 * S / X⁻¹) ≤ 2000 * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left w463900 (by positivity)
    have h3 : 2000 * N * S * (2 * S * X) ≤ 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have h4 : 2 * β * T ^ 3 * R₀ + 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤
        β * T ^ 10 * R₀ ^ 2 * X := by
      have w122025 : (288000 : ℝ) + 2 ≤ T ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
        norm_num at this ⊢; linarith
      have hX1 : 1 ≤ X := by nlinarith
      have w043364 : R₀ ≤ R₀ ^ 2 := by nlinarith
      have e1 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have a1 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ w857782 (by norm_num)
        have a2 : T ^ 3 * R₀ ≤ T ^ 6 * R₀ ^ 2 := mul_le_mul a1 w043364 (by positivity) (by positivity)
        have a3 : T ^ 6 * R₀ ^ 2 ≤ T ^ 6 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
        have w560602 : β * (T ^ 3 * R₀) ≤ β * (T ^ 6 * R₀ ^ 2 * X) :=
          mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
        nlinarith
      have e2 : 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤ 288000 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have : T ^ 6 * R₀ ^ 2 * X ≤ β * T ^ 6 * R₀ ^ 2 * X := by
          have : 0 ≤ T ^ 6 * R₀ ^ 2 * X := by positivity
          nlinarith
        nlinarith
      have w694113 : (288000 + 2) * (β * T ^ 6 * R₀ ^ 2 * X) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
        have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 4 * (β * T ^ 6 * R₀ ^ 2 * X) := by ring
        rw [this]; gcongr
      linarith
    linarith
  · have hk := hNX
    have hy : 0 < w268332⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < w268332⁻¹ := by positivity
    nlinarith

theorem w071759 {T w268332 : ℝ} (hT : 100 ≤ T) (w236722 : 1 ≤ w268332) :
    4 * w001460 (2 * (w268332 ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * w268332⁻¹ := by
  have hy0 : 0 < w268332⁻¹ := by positivity
  have hy1 : w268332⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w236722
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have w070823 : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := w268332⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (w268332 ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have w159705 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have w265392 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with w709570
  have w846707 : 0 < t := by positivity
  have w038255 : t ≤ 1 := by
    have w747348 : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul w159705 w265392 (by positivity) (by positivity)
    have w583709 : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [w709570]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge w846707 w038255 (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [w709570]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [w709570]; ring, w070823, mul_one]
  have w660186 : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul w159705 hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold w001460
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt w660186
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem w870187 {T X R₀ β w268332 N S B : ℝ} (hT : 100 ≤ T) (hX : w268332 * T ^ 3 = X) (w236722 : 1 ≤ w268332) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (w268332⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w247114 : w268332 ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ w857782)
  have w157548 : 8 * S * N ^ 3 * B / (w268332⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * w268332 ^ 3) := by
    have : w268332 ≠ 0 := by positivity
    field_simp; ring
  rw [w157548]
  have h1 : 8 * S * N ^ 3 * B * (1000 * w268332 ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have w966046 : 0 ≤ X := by rw [← hX]; positivity
    have w221876 : 0 ≤ R₀ := by linarith
    have w814361 : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have w966046 : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

end w883580
