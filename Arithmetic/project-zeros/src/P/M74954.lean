module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.w452109

theorem v536114 {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

theorem w164552 {c : ℕ} {T lo hi lam : ℝ} (hT : 100 ≤ T) (hlo : 0 < lo) (w396782 : lo ≤ lam)
    (w605702 : lam ≤ 8 * T ^ 5 * hi) :
    (T ^ 24) ^ c ≤ ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ∧
      ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo / (4 * (T ^ 24) ^ c) ≤ lam / ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (one_le_pow₀ w857782)
  have hx1 : (1 : ℝ) ≤ lam / lo := (one_le_div hlo).mpr w396782
  have w350689 : (1 : ℝ) ≤ ⌈lam / lo⌉₊ := hx1.trans (Nat.le_ceil _)
  have w158765 := v536114 hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := Nat.le_ceil _
  have w304552 := v536114 hP1
  have w740422 : 0 < lam := hlo.trans_le w396782
  have hkle : (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := by
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ (2 * (lam / lo)) * (2 * (T ^ 24) ^ c) :=
          mul_le_mul w158765 w304552 (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (lam / lo) * (T ^ 24) ^ c := by ring
  have w532320 : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := by
    have : (0 : ℝ) < ⌈(T ^ 24) ^ c⌉₊ := by linarith
    exact mul_pos (by linarith) this
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · calc (T ^ 24) ^ c = 1 * (T ^ 24) ^ c := (one_mul _).symm
      _ ≤ (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := mul_le_mul w350689 hm1 (by positivity) (by linarith)
  · have w798747 : 32 * T ^ 5 ≤ 40 * T ^ 24 := by
      have : T ^ 5 ≤ T ^ 24 := pow_le_pow_right₀ w857782 (by norm_num)
      have : 0 ≤ T ^ 5 := by positivity
      linarith
    have w094699 : 0 ≤ hi / lo := by
      have : 0 ≤ hi := by
        by_contra hneg
        have hneg : hi < 0 := not_le.mp hneg
        have : 8 * T ^ 5 * hi < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
        linarith
      positivity
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := hkle
      _ ≤ 4 * (8 * T ^ 5 * hi / lo) * (T ^ 24) ^ c := by gcongr
      _ = (hi / lo) * (T ^ 24) ^ c * (32 * T ^ 5) := by ring
      _ ≤ (hi / lo) * (T ^ 24) ^ c * (40 * T ^ 24) := by gcongr
      _ = 40 * (hi / lo) * (T ^ 24) ^ (c + 1) := by ring
  · rw [div_le_div_iff₀ (by positivity) w532320]
    calc lo * ((⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊) ≤ lo * (4 * (lam / lo) * (T ^ 24) ^ c) := by gcongr
      _ = lam * (4 * (T ^ 24) ^ c) := by field_simp

theorem w455555 {c : ℕ} {T lo hi : ℝ} (hT : 100 ≤ T) (hlo : 0 < lo) (hlh : lo < hi) :
    8 * hi / lo + 1 ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      (T ^ 24) ^ c ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo ≤ 2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ)) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) *
          (2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ))) ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ w857782 (by norm_num))
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have hx1 : (1 : ℝ) ≤ hi / lo := (one_le_div hlo).mpr hlh.le
  have w350689 : hi / lo ≤ (⌈hi / lo⌉₊ : ℝ) := Nat.le_ceil _
  have w158765 := v536114 hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := Nat.le_ceil _
  have w304552 := v536114 hP1
  set a : ℝ := (⌈hi / lo⌉₊ : ℝ) with ha
  set m : ℝ := (⌈(T ^ 24) ^ c⌉₊ : ℝ) with hm
  set P : ℝ := (T ^ 24) ^ c with hP
  set x : ℝ := hi / lo with hx
  have ham : x * 1 ≤ a * m := mul_le_mul w350689 (hP1.trans hm1) (by norm_num) (by linarith)
  have w732393 : a * m ≤ (2 * x) * (2 * P) := mul_le_mul w158765 w304552 (by linarith) (by linarith)
  have w053627 : (2 : ℝ) ≤ 8 * a * m + 1 := by nlinarith
  have w306636 : (0 : ℝ) < 8 * a * m + 1 := by linarith
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 8 * hi / lo = 8 * x := by rw [hx]; ring
    rw [this]; nlinarith
  · nlinarith
  · have hxP : 1 ≤ x * P := one_le_mul_of_one_le_of_one_le hx1 hP1
    calc 8 * a * m + 1 ≤ 8 * ((2 * x) * (2 * P)) + x * P := by nlinarith
      _ = x * P * 33 := by ring
      _ ≤ x * P * (40 * T ^ 24) := by gcongr; linarith
      _ = 40 * x * (T ^ 24) ^ (c + 1) := by rw [hP]; ring
  · have : 1 / (8 * a * m + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) w053627
    nlinarith
  · have heq : (8 * a * m + 1) * (2 * lo * (1 - 1 / (8 * a * m + 1))) = 16 * lo * (a * m) := by
      field_simp; ring
    rw [heq]
    have w246520 : lo * x = hi := by rw [hx]; field_simp
    calc 16 * lo * (a * m) ≤ 16 * lo * ((2 * x) * (2 * P)) := by gcongr
      _ = 64 * (lo * x) * P := by ring
      _ = 64 * hi * P := by rw [w246520]
      _ ≤ 66 * hi * (P * T ^ 24) := by
          have hhi : 0 ≤ hi := by linarith
          have : P ≤ P * T ^ 24 := le_mul_of_one_le_right (by linarith) (by linarith)
          nlinarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by rw [hP]; ring

theorem w744814 {c C : ℕ} {S T lo hi lam : ℝ} {Y k : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hTS : T ^ 24 ≤ S) (hlo : 1 ≤ lo) (hlh : lo < hi) (hX : (S * hi / lo) ^ C ≤ lo)
    (hY : (hi * S) ^ C ≤ Y) (w605702 : 0 < lam) (hk : (k : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1))
    (ht : lo / (4 * (T ^ 24) ^ c) ≤ lam / k) (w229106 : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1)) :
    ((k : ℝ) * T ^ 24) ^ c ≤ lam / k ∧ lam ^ c ≤ Y ∧ lam ≤ hi * (T ^ 24) ^ (c + 2) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ w857782 (by norm_num))
  set R : ℝ := T ^ 24 with w726349
  have hS : (100 : ℝ) ≤ S := hR.trans hTS
  have w971163 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have hx1 : (1 : ℝ) ≤ hi / lo := (one_le_div w971163).mpr hlh.le
  have w522222 : S * hi / lo = S * (hi / lo) := by ring
  have w356625 : S ≤ S * hi / lo := by rw [w522222]; exact le_mul_of_one_le_right (by linarith) hx1
  set X : ℝ := S * hi / lo with w836095
  have w599529 : (100 : ℝ) ≤ X := hS.trans w356625
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have w365658 : R ≤ X := hTS.trans w356625
  have w400209 : (c + 3) * c + (c + 1) ≤ C := by nlinarith
  have w238992 : (c + 2) * c ≤ C := by nlinarith
  have w757177 : lam ≤ hi * R ^ (c + 2) := by
    calc lam ≤ 66 * hi * R ^ (c + 1) := w229106
      _ ≤ R * hi * R ^ (c + 1) := by gcongr; linarith
      _ = hi * R ^ (c + 2) := by ring
  refine ⟨?_, ?_, w757177⟩
  · have w942730 : (k : ℝ) * R ≤ X ^ (c + 3) := by
      calc (k : ℝ) * R ≤ 40 * (hi / lo) * R ^ (c + 1) * R := by gcongr
        _ = 40 * ((hi / lo) * R) * R ^ (c + 1) := by ring
        _ ≤ X * X * X ^ (c + 1) := by
            have h1 : (hi / lo) * R ≤ X := by
              have := mul_le_mul_of_nonneg_left hTS (by positivity : (0 : ℝ) ≤ hi / lo)
              calc (hi / lo) * R ≤ (hi / lo) * S := this
                _ = X := by rw [w522222]; ring
            have h2 : R ^ (c + 1) ≤ X ^ (c + 1) := pow_le_pow_left₀ (by linarith) w365658 _
            gcongr; linarith
        _ = X ^ (c + 3) := by ring
    have w251704 : 4 * R ^ c ≤ X ^ (c + 1) := by
      calc 4 * R ^ c ≤ X * X ^ c :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) w365658 c) (by positivity) (by linarith)
        _ = X ^ (c + 1) := by ring
    have w036682 : X ^ ((c + 3) * c) * (4 * R ^ c) ≤ lo := by
      calc X ^ ((c + 3) * c) * (4 * R ^ c) ≤ X ^ ((c + 3) * c) * X ^ (c + 1) := by gcongr
        _ = X ^ ((c + 3) * c + (c + 1)) := (pow_add X _ _).symm
        _ ≤ X ^ C := pow_le_pow_right₀ hX1 w400209
        _ ≤ lo := hX
    calc ((k : ℝ) * R) ^ c ≤ (X ^ (c + 3)) ^ c := pow_le_pow_left₀ (by positivity) w942730 c
      _ = X ^ ((c + 3) * c) := by rw [← pow_mul]
      _ ≤ lo / (4 * R ^ c) := by rw [le_div_iff₀ (by positivity)]; exact w036682
      _ ≤ lam / k := ht
  · have w926722 : (1 : ℝ) ≤ hi * S := by nlinarith
    have hl : lam ≤ (hi * S) ^ (c + 2)     := by
      calc lam ≤ hi * R ^ (c + 2) := w757177
        _ ≤ hi * S ^ (c + 2) := by gcongr
        _ ≤ hi ^ (c + 2) * S ^ (c + 2)     := by
            gcongr; exact le_self_pow₀     hhi (by omega)
        _ = (hi * S) ^ (c + 2) := by ring
    calc lam ^ c ≤ ((hi * S) ^ (c + 2))    ^ c := pow_le_pow_left₀ w605702.le hl c
      _ = (hi * S) ^ ((c + 2) * c) := by   rw [← pow_mul]
      _ ≤ (hi * S) ^ C := pow_le_pow_right₀ w926722 w238992
      _ ≤ Y := hY

end w883580.w452109
