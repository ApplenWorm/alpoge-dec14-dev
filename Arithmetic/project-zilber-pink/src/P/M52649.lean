module
public import P.M06398
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace w548397

section w948154
variable {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem w930348 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) : S ^ 10 ≤ wd := by
  have hS : (100 : ℝ) ≤ S := w907243.w219248.1
  have w012822 : 1 ≤ g.w400052 L := by
    unfold w566519.w400052
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w907243.m_ge
  have h1 : S ^ 10 ≤ S ^ κ := pow_le_pow_right₀ (by linarith) w907243.w451418
  have h2 : S ^ κ ≤ (S * g.w400052 L) ^ κ :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) w012822) κ
  have h3 : g.β ≤ g.w274817 L := by
    unfold w566519.w274817
    exact le_mul_of_one_le_right g.w751549.le w012822
  have h4 : g.w274817 L ≤ g.w274817 L * (m : ℝ) ^ (40 * κ + 2) :=
    le_mul_of_one_le_right (g.w751549.le.trans h3) (one_le_pow₀ hm1)
  linarith [w907243.w911430, w907243.w622578]

theorem w949667 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) {n q : ℕ}
    (hq : w755899 κ ω m ℓ S wd n q) (ι : Type) [Fintype ι] [DecidableEq ι] :
    w323743 ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  have hS : (100 : ℝ) ≤ S := w907243.w219248.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w907243.m_ge
  have w721472 := w930348 w907243
  have hX : S ^ 11 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : S ^ 10 ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
      have w807260 : 0 < wd := lt_of_lt_of_le (by positivity) w721472
      have : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left w807260.le (one_le_pow₀ hm1)
      linarith
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := le_trans (one_le_pow₀ (by linarith)) hX
  have w123109 : 8 * S ^ 40 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
    have w754179 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hX1 w907243.w451418
    have w206190 : (S ^ 11) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hX 10
    have w852979 : (8 : ℝ) ≤ S ^ 70 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
    have : 8 * S ^ 40 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]
      calc 8 * S ^ 40 ≤ S ^ 70 * S ^ 40 := mul_le_mul_of_nonneg_right w852979 (by positivity)
        _ = S ^ 110 := by ring
    linarith
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [w907243.w378657]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [w907243.w451418] : κ ≠ 0)
    linarith [w907243.w182705, w907243.w378657]
  have w463900 : Real.log q ≤ S := by
    have h3 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [w907243.w378657]) hℓ 2
      nlinarith
    have h4 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [w907243.w451418])
    linarith [hq.2, w907243.w414919]
  have hP : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    intro P hP
    have := hq.1 P hP
    have w773064 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    nlinarith
  refine ⟨fun _ => ⟨w463900, fun P hP' => ?_⟩, hP⟩
  have w376869 := hP P hP'
  have w773064 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
  have w835981 : S ^ 20 ≤ S ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  show 4 * (P : ℝ) ^ n * S ^ 20 ≤ q
  have : 4 * (P : ℝ) ^ n * S ^ 20 ≤ 8 * (P : ℝ) ^ n * S ^ 40 := by
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  linarith

theorem w323483 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : w755899 κ ω m ℓ S wd n q) : w755899 κ' ω m ℓ S wd n q := by
  have hS : (100 : ℝ) ≤ S := w907243.w219248.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w907243.m_ge
  have w721472 := w930348 w907243
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have h1 : (1 : ℝ) ≤ wd := le_trans (one_le_pow₀ (by linarith)) w721472
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hκ) (by positivity)

theorem w903494 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : w755899 κ ω m ℓ S wd (2 * m) q) : w755899 κ ω m ℓ S wd 1 q := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w907243.m_ge
  have hm : 1 ≤ 2 * m := by
    have : 1 ≤ m := by exact_mod_cast hm1
    omega
  have hS : (100 : ℝ) ≤ S := w907243.w219248.1
  have w807260 : 0 < wd := lt_of_lt_of_le (by positivity) (w930348 w907243)
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (by norm_num) (ω.w899016 P hP))
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hP1 hm)
    (pow_nonneg (by positivity) _)

theorem w412144 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ ((m : ℝ) ^ 30)⁻¹) :
    (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 3 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S ≤ 1 ∧
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 + 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 *
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e) * (2 * m * ℓ) ≤
        (((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2 := by
  have hx : (10 : ℝ) ^ 6 ≤ m := w907243.m_ge
  have hx0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hx
  have hx1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hx
  have w671926 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hA := w907243.w349825
  have w938736 : (m : ℝ) ^ 30 ≤ S := le_trans (pow_le_pow_right₀ hx1 (by linarith [w907243.w451418])) w907243.w414919
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [w907243.w378657]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [w907243.w451418] : κ ≠ 0)
    linarith [w907243.w182705, w907243.w378657]
  have w122429 : 0 ≤ ℓ := by linarith [w907243.w378657]
  set U : ℝ := ((m : ℝ) ^ 24)⁻¹ with hU
  have w416294 : 0 ≤ U := by positivity
  have w456038 : (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ ≤ 2 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hA
      _ = 2 * U * (m : ℝ) ^ 30 := by rw [hU]; field_simp
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ w671926 hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have w475049 : ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ ≤ 4 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := hA2
      _ ≤ 4 * (m : ℝ) ^ 14 := by
        have : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ hx1 (by norm_num)
        linarith
      _ = 4 * U * (m : ℝ) ^ 38 := by rw [hU]; field_simp
  have w379854 : ((m : ℝ) ^ 30)⁻¹ ≤ U := by
    rw [hU]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have w303567 : 1 / S ≤ U := by
    rw [one_div]
    exact le_trans (inv_anti₀ (by positivity) w938736) w379854
  have hS0 : 0 ≤ 1 / S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) w938736
    positivity
  have w435535 : U ≤ 1 / 100 := by
    rw [hU, inv_le_comm₀ (by positivity) (by norm_num)]
    calc ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
      _ ≤ (m : ℝ) := by linarith
      _ ≤ (m : ℝ) ^ 24 := le_self_pow₀ hx1 (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by positivity
  have w055743 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ := by positivity
  have w803891 : 3 / S = 3 * (1 / S) := by ring
  have w316344 : 4 / S = 4 * (1 / S) := by ring
  refine ⟨by linarith, by linarith, by rw [w803891]; linarith, by rw [w316344]; linarith, ?_⟩
  set E := (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e with hE
  have w958687 : E ≤ 16 * U := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have w076856 : 0 ≤ E := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have w333658 : 0 ≤ 2 * (m : ℝ) * ℓ := by positivity
  have hz : 2 * (m : ℝ) * ℓ ≤ 2 * (m : ℝ) * m := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have hB0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 := by positivity
  have step : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 * E * (2 * m * ℓ) ≤
      10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) := by
    have h1 : (((2 : ℝ) ^ h) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hA2 hB0
    have h2 := mul_le_mul h1 w958687 w076856 (by positivity)
    have h3 := mul_le_mul h2 hz w333658 (by positivity)
    nlinarith
  have w471838 : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) =
      ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) := by
    rw [hU]; field_simp; norm_num
  have w829658 : 2560000 * ((m : ℝ) ^ 10)⁻¹ ≤ ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 6)
    calc (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := this
      _ = ((m : ℝ) ^ 4)⁻¹ * (m : ℝ) ^ 10 := by field_simp
  have hsq : (((m : ℝ) ^ 2)⁻¹) ^ 2 = ((m : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hsq]
  have : ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hB0
  nlinarith

theorem w002239 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G ∧
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + S ^ 31 ≤
        ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3) ∧
      (((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ ω.Λ := by
  have hS : (100 : ℝ) ≤ S := w907243.w219248.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w907243.m_ge
  have w848464 : (1 : ℝ) ≤ 200 * ℓ := by linarith [w907243.w378657]
  have hκ := w907243.w451418
  have w012822 : 1 ≤ g.w400052 L := by
    unfold w566519.w400052
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have hk : S ^ 10 ≤ (k : ℝ) := le_trans (pow_le_pow_right₀ (by linarith) hκ) w907243.w354613
  have w578897 : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ (by linarith)) hk
  have w302204 : S ^ 11 ≤ (k : ℝ) * S := by
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ (k : ℝ) * S := mul_le_mul_of_nonneg_right hk (by linarith)
  have w940987 : (1 : ℝ) ≤ (k : ℝ) * S := le_trans (one_le_pow₀ (by linarith)) w302204
  have hβ : S ^ 31 ≤ g.β := by
    have h1 : (S ^ 11) ^ 10 ≤ ((k : ℝ) * S) ^ 10 := pow_le_pow_left₀ (by positivity) w302204 10
    have h2 : ((k : ℝ) * S) ^ 10 ≤ ((k : ℝ) * S) ^ κ := pow_le_pow_right₀ w940987 hκ
    have h3 : ((k : ℝ) * S) ^ κ ≤ (k : ℝ) * ((k : ℝ) * S) ^ κ :=
      le_mul_of_one_le_left (by positivity) w578897
    have h4 : S ^ 31 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [w907243.w791892]
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hj : g.β ≤ g.w274817 L := by
    unfold w566519.w274817
    exact le_mul_of_one_le_right g.w751549.le w012822
  have hj1 : (1 : ℝ) ≤ g.w274817 L := le_trans w195375 hj
  have w462557 : g.w274817 L ≤ wd := le_trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)) w907243.w622578
  have w440743 : S ^ 31 ≤ wd := by linarith
  have w655779 : (1 : ℝ) ≤ wd := by linarith
  have w048192 : (m : ℝ) ^ 12 ≤ wd := by
    have h1 : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
    have h2 : (m : ℝ) ^ (40 * κ + 2) ≤ g.w274817 L * (m : ℝ) ^ (40 * κ + 2) :=
      le_mul_of_one_le_left (by positivity) hj1
    linarith [w907243.w622578]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    have := pow_le_pow_left₀ (by positivity) w907243.w349825 2
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := this
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hP1 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ w848464
  have w022361 : (200 * ℓ) ^ κ ≤ (m : ℝ) := w907243.w182705
  have hc3 : (11 : ℝ) ≤ (200 * ℓ) ^ 3 := by
    have h4 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [w907243.w378657]
    have h5 := pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at h5
    linarith
  set A : ℝ := (2 : ℝ) ^ h with w948971
  set M : ℝ := (m : ℝ) * wd with w357003
  set w313887 : ℝ := (200 * ℓ) ^ κ with w791947
  have hM1 : wd ≤ M := le_mul_of_one_le_left (by linarith) hm1
  have w966046 : 0 ≤ A ^ 2 * m * M * w313887 := by positivity
  have hX1 : A * (A * m * M * w313887) = A ^ 2 * m * M * w313887 := by ring
  have w888333 : A * (A * (5 * (m * M) * w313887)) = 5 * (A ^ 2 * m * M * w313887) := by ring
  have w780938 : (1 : ℝ) ≤ m * w313887 := one_le_mul_of_one_le_of_one_le hm1 hP1
  have w969859 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
  have w571516 : A ^ 2 * M ≤ A ^ 2 * m * M * w313887 := by
    have : A ^ 2 * m * M * w313887 = A ^ 2 * M * (m * w313887) := by ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) w780938
  have w754126 : M ≤ A ^ 2 * m * M * w313887 := le_trans (le_mul_of_one_le_left (by positivity) w969859) w571516
  have w681511 : S ^ 31 ≤ A ^ 2 * m * M * w313887 := by linarith
  have hXm : A ^ 2 * m * M * w313887 ≤ 4 * (m : ℝ) ^ 15 * wd := by
    have h1 : A ^ 2 * m * M * w313887 ≤ (4 * (m : ℝ) ^ 12) * m * M * m := by
      have hmM : (0 : ℝ) ≤ m * M := by positivity
      calc A ^ 2 * m * M * w313887 = A ^ 2 * (m * M) * w313887 := by ring
        _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) * m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hA2 hmM)       w022361 (by positivity) (by positivity)
        _ = (4 * (m : ℝ) ^ 12) * m * M * m := by ring
    calc A ^ 2 * m * M * w313887 ≤ (4 * (m : ℝ) ^ 12) * m * M * m := h1
      _ = 4 * (m : ℝ) ^ 15 * wd := by rw [w357003]; ring
  have w600165 : (200 * ℓ) ^ (κ + 3) = w313887 * (200 * ℓ) ^ 3 := by rw [w791947, pow_add]
  refine ⟨?_, ?_, ?_⟩
  ·
    have w417284 : 256 * (m : ℝ) ^ 15 * wd ≤ G := by
      have w466624 : (m : ℝ) ^ 7 ≤ wd ^ 3 := by
        have : wd ≤ wd ^ 3 := le_self_pow₀ w655779 (by norm_num)
        have : (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 12 := pow_le_pow_right₀ hm1 (by norm_num)
        linarith
      have : 256 * (m : ℝ) ^ 15 * wd ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have e : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by ring
        rw [e]
        have e2 : 256 * (m : ℝ) ^ 15 * wd = 256 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left w466624 (by positivity)
      linarith [w907243.w014980]
    have w688451 : 12 * S ^ 31 ≤ G := by
      have w164070 : (12 : ℝ) ≤ S ^ 19 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
      have : 12 * S ^ 31 ≤ S ^ 50 := by
        calc 12 * S ^ 31 ≤ S ^ 19 * S ^ 31 := mul_le_mul_of_nonneg_right w164070 (by positivity)
          _ = S ^ 50 := by ring
      linarith [w907243.w219248.2.1]
    have w289531 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hX1, w888333]
    nlinarith
  ·
    rw [hX1, w888333, w600165]
    have : 11 * (A ^ 2 * m * M * w313887) ≤ A ^ 2 * m * M * (w313887 * (200 * ℓ) ^ 3) := by
      have e : A ^ 2 * m * M * (w313887 * (200 * ℓ) ^ 3) = (A ^ 2 * m * M * w313887) * (200 * ℓ) ^ 3 := by ring
      rw [e, mul_comm 11]
      exact mul_le_mul_of_nonneg_left hc3 w966046
    linarith
  ·
    have w505829 : (200 * ℓ) ^ (κ + 3) ≤ (m : ℝ) ^ 2 := by
      have h1 : (200 * ℓ) ^ (κ + 3) ≤ (200 * ℓ) ^ (κ + κ) := pow_le_pow_right₀ w848464 (by omega)
      have h2 : (200 * ℓ) ^ (κ + κ) = w313887 * w313887 := by rw [w791947, pow_add]
      have h3 : w313887 * w313887 ≤ (m : ℝ) * m := mul_le_mul w022361 w022361 (by positivity) (by positivity)
      nlinarith
    have hpr : A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ 4 * (m : ℝ) ^ 16 * wd := by
      calc A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ (4 * (m : ℝ) ^ 12) * m * M * (m : ℝ) ^ 2 := by
            apply mul_le_mul _ w505829 (by positivity) (by positivity)
            have hmM : (0 : ℝ) ≤ m * M := by positivity
            calc A ^ 2 * m * M = A ^ 2 * (m * M) := by ring
              _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) := mul_le_mul_of_nonneg_right hA2 hmM
              _ = (4 * (m : ℝ) ^ 12) * m * M := by ring
        _ = 4 * (m : ℝ) ^ 16 * wd := by rw [w357003]; ring
    have w211003 : 0 ≤ A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) := by positivity
    have hsq : (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ 16 * (m : ℝ) ^ 32 * wd ^ 2 := by
      calc (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ (4 * (m : ℝ) ^ 16 * wd) ^ 2 :=
            pow_le_pow_left₀ w211003 hpr 2
        _ = 16 * (m : ℝ) ^ 32 * wd ^ 2 := by ring
    have w081952 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) w655779
      nlinarith
    have w512847 : 16 * (m : ℝ) ^ 32 * wd ^ 2 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 := by
      have w562518 : (m : ℝ) ^ 12 ≤ wd ^ 8 := le_trans w048192 (le_self_pow₀ w655779 (by norm_num))
      have w639091 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ (by linarith)
      have e : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 = 4 ^ 10 * ((m : ℝ) ^ 20 * wd ^ 2) * wd ^ 8 * S ^ 10 := by ring
      rw [e]
      have e2 : 16 * (m : ℝ) ^ 32 * wd ^ 2 = 16 * ((m : ℝ) ^ 20 * wd ^ 2) * (m : ℝ) ^ 12 * 1 := by ring
      rw [e2]
      have hb : (0 : ℝ) ≤ (m : ℝ) ^ 20 * wd ^ 2 := by positivity
      apply mul_le_mul _ w639091 (by norm_num) (by positivity)
      apply mul_le_mul _ w562518 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hb
    have w180398 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ w081952 hκ
    linarith [w907243.w148463]

end w948154

end w548397
end w883580
