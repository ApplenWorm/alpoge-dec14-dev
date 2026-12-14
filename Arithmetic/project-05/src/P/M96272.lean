import P.M54505
import P.M06750

namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893
open v686540 (w406357 w623776 w521024 w389813)

theorem w981929 (a : ℕ) :
    4 * (a + 1) + (4 * a + 11) + (4 * a + 11 + 1) * ((4 * a ^ 2 + 2 * a + 1) * a) < 20 * (a + 1) ^ 4 := by
  have : 20 * (a + 1) ^ 4 = 4 * (a + 1) + (4 * a + 11) + (4 * a + 11 + 1) * ((4 * a ^ 2 + 2 * a + 1) * a) +
    (4 * a ^ 4 + 24 * a ^ 3 + 92 * a ^ 2 + 60 * a + 5) := by ring
  omega

theorem w820749 (a : ℕ) :
    a + ((a + (4 * a + 15) * a + 1) * a + 2) + (a * a + 10) + (4 * a + 8) ≤ 20 * (a + 1) ^ 4 := by
  have : 20 * (a + 1) ^ 4 = a + ((a + (4 * a + 15) * a + 1) * a + 2) + (a * a + 10) + (4 * a + 8) +
    (20 * a ^ 4 + 76 * a ^ 3 + 103 * a ^ 2 + 74 * a) := by ring
  omega

theorem w254975 {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ a) (hd : d ≤ a) (hn : n ≤ a) (hak : a ≤ k) :
    w846084.w892680 d n (w285131 k s) ≤ (2 * k + 2) ^ (a + (4 * a + 15) * a) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ a :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * w285131 k s ≤ (2 * k + 2) ^ (4 * a + 14) := by
    rw [w532432 k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * a + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (w623776 hk hs))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * w285131 k s + 1 ≤ (2 * k + 2) ^ (4 * a + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * a + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * a + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * a + 15 = 4 * a + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ ((Nat.pow_le_pow_left h₃ _).trans (Nat.pow_le_pow_right (by positivity) hn))

theorem w850549 {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ a) (hd : d ≤ a) (hn : n ≤ a) (hak : a ≤ k) :
    Real.log ((w889255 d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (a * a + 4) : ℕ) : ℝ) := by
  have hg := w521024 hk hs hd hn
  have hG : (4 * a + 14) * 3 ^ (a * a) + 2 ≤ (2 * k + 2) ^ (a * a + 3) := by
    have h1 : 1 ≤ 3 ^ (a * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * a + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (a * a) * (4 * a + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (a * a) * (2 * k + 2) ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * a + 14) * 3 ^ (a * a) = G at hg hG
  have h₁ : (w889255 d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((w889255 d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show a * a + 4 = a * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem w398101 [v074912] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (w143865 : 0 < n) (hn : n ≤ a) (hs : s ≤ a)
    (hak : a ≤ k) (hR : v074912.sz k = (2 * k + 2) ^ E) (hE : 20 * (a + 1) ^ 4 ≤ E)
    (w910240 : v992182 ι n s k ≤ w846084.w892680 (Fintype.card ι) n (w285131 k s)) : w885911 ι κ φ n s k := by
  have ha : 1 ≤ a := le_trans w143865 hn
  have hk : 1 ≤ k := ha.trans hak
  have q := w406357 k
  have hX := w623776 hk hs
  have hg := w910240.trans (w254975 hk hs hι hn hak)
  have hw := (w820749 a).trans hE
  have he := (w981929 a).trans_le hE
  clear hE w910240
  generalize a + (4 * a + 15) * a = G at hg hw
  have w292498 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ v074912.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : v992182 ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have w437185 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (w199494 k s hk))
  have w284504 := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs.trans hak, w851835 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * a + 11 + 1) ≤ w864701 k s / 2 := by
      rw [w384700 k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos w437185 two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * a + 11 + 1) := by exact_mod_cast w284504
      linarith
    have hc := Nat.mul_le_mul_left (4 * a + 11 + 1) (w949381.w978341 hι hκ hφ hn hs)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (w389813 hk hs) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [w384700 k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ w437185]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ v074912.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (w284504.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have w463900 := w850549 hk hs     hι hn hak
    have heq : w164545 k / k * (v074912.sz k : ℝ) = (v074912.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by unfold w164545; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (a * a + 4) ≤ (2 * k + 2) ^ (a * a + 4 + 1) := by
      rw [pow_succ' _ (a * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (a * a + 4) + 2) * (12 * k ^ 3) ≤ v074912.sz k := by
      have h4 := four (a * a + 4 +    1)
      have h1 := one (a * a + 4 +     1)
      refine le_trans ?_ (up (e :=    a * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (a * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (a * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤ v074912.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ a :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
    have h₂ : (v992182 ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := a + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ a]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

theorem w718524 : w110772 := fun ι _ _ _ _ _ n s a k hι hκ hφ w143865 hn hs hak =>
  letI := w337545 a
  w398101 hι hκ hφ w143865 hn hs hak (E := 20 * (a + 1) ^ 4) rfl le_rfl
    (min_le_left (w846084.w892680 (Fintype.card ι) n (w285131 k s)) (w424983 (Fintype.card ι) n (w285131 k s)))

end w439130.w949381.w391179
