module
public import P.M00923
public import P.M35996

public section
noncomputable section
namespace w439130.w250134.w618655.w458500
open w439130.V.w618655

theorem w796135 (m : ℤ) : 0 ≤ v023688 m :=
  Real.log_nonneg (le_max_left _ _)

theorem w269138 {m : ℤ} (hm : m ≠ 0) : v023688 m = Real.log |(m : ℝ)| := by
  rw [v023688, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

theorem w341175 {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (a e : ℕ) :
    v023688 (m ^ a * n ^ e) = a * v023688 m + e * v023688 n := by
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hm)
  have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  rw [w269138 (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hn)), w269138 hm,
    w269138 hn]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Real.log_mul (pow_ne_zero _ hm') (pow_ne_zero _ hn'),
    Real.log_pow, Real.log_pow]

theorem w956097 {m : ℤ} (hm : m ≠ 0) (n : ℕ) : v023688 (m ^ n) = n * v023688 m := by
  simpa using w341175 hm one_ne_zero n 0

theorem w345721 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 b P) (m : σ →₀ ℕ) :
    v023688 (P.coeff m) ≤ b := by
  have habs : (P.coeff m).natAbs ≤ 2 ^ b := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hP.2
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      positivity
  have hle : max 1 |((P.coeff m : ℤ) : ℝ)| ≤ 2 ^ b := by
    refine max_le (one_le_pow₀ one_le_two) ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast habs
  calc v023688 (P.coeff m) ≤ Real.log (2 ^ b) := Real.log_le_log (by positivity) hle
    _ = b * Real.log 2 := Real.log_pow _ _
    _ ≤ b * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
    _ = b := mul_one _

theorem w535567 {G : ℕ → ℕ} (hG : w767388 G) {g d t a e k w648733 bs B w535527 N : ℕ} (hg : 1 ≤ g)
    (hd : d ≤ g) (ht : t ≤ G g) (ha : a = g * (d * t * g + 1)) (w789554 : e + k ≤ G (g + a))
    (hgs : w648733 = d + a + e + k + g) (hbs : bs = G g + g + a + e + 2) (hB : B = d * (G g * g))
    (w074345 : w535527 = G w648733 + g + 2 + bs + 2 * B + a * g + e * B)
    (hN : N ≤ d + (g + 3) + (g + 2) + 2 + 1 + w535527) : G N * bs ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, w424931, -⟩ := w174552 G hG
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g :=
    fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x + y ≤ G^[i + 1] g :=
    fun hx hy => (w424931 _ _ _ _ hx hy).1
  have mul : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x * y ≤ G^[i + 1] g :=
    fun hx hy => (w424931 _ _ _ _ hx hy).2.1
  have app : ∀ {x i : ℕ}, x ≤ G^[i] g → G x ≤ G^[i + 1] g :=
    fun hx => (w424931 _ _ _ _ hx hx).2.2.2.2.2
  have h0 : g ≤ G^[0] g := le_rfl
  have w579870 : d ≤ G^[0] g := hd
  have one : 1 ≤ G^[0] g := hg
  have two : 2 ≤ G^[1] g := add one one
  have w048693 : G g ≤ G^[1] g := app h0
  have hdt : d * t ≤ G^[2] g := mul (up w579870 zero_le_one) (ht.trans w048693)
  have w655682 : d * t * g + 1 ≤ G^[4] g :=
    add (mul hdt (up h0 (by norm_num))) (up one (by norm_num))
  have w837709 : a ≤ G^[5] g := ha ▸ mul (up h0 (by norm_num)) w655682
  have h7 : G (g + a) ≤ G^[7] g := app (add (up h0 (by norm_num)) w837709)
  have he : e ≤ G^[7] g := ((Nat.le_add_right e k).trans w789554).trans h7
  have hk : k ≤ G^[7] g := ((Nat.le_add_left k e).trans w789554).trans h7
  have hda : d + a ≤ G^[8] g := add (up w579870 (by norm_num)) (up w837709 (by norm_num))
  have w063884 : d + a + e ≤ G^[9] g := add hda (up he (by norm_num))
  have w996445 : d + a + e + k ≤ G^[10] g := add w063884 (up hk (by norm_num))
  have hgs' : G w648733 ≤ G^[12] g := hgs ▸ app (add w996445 (up h0 (by norm_num)))
  have w223028 : G g + g + a ≤ G^[6] g :=
    add (up (add w048693 (up h0 (by norm_num))) (by norm_num)) (up w837709 (by norm_num))
  have w477650 : bs ≤ G^[9] g :=
    hbs ▸ add (add (up w223028 (by norm_num)) (up he (by norm_num))) (up two (by norm_num))
  have hB' : B ≤ G^[3] g := hB ▸ mul (up w579870 (by norm_num)) (mul w048693 (up h0 (by norm_num)))
  have w680246 : G w648733 + g ≤ G^[13] g := add hgs' (up h0 (by norm_num))
  have w393551 : G w648733 + g + 2 ≤ G^[14] g := add (up w680246 le_rfl) (up two (by norm_num))
  have w570669 : G w648733 + g + 2 + bs ≤ G^[15] g := add w393551 (up w477650 (by norm_num))
  have w533307 : G w648733 + g + 2 + bs + 2 * B ≤ G^[16] g :=
    add w570669 (up (mul (up two (by norm_num)) hB') (by norm_num))
  have w638758 : G w648733 + g + 2 + bs + 2 * B + a * g ≤ G^[17] g :=
    add w533307 (up (mul w837709 (up h0 (by norm_num))) (by norm_num))
  have w394110 : w535527 ≤ G^[18] g := w074345 ▸ add w638758 (up (mul he (up hB' (by norm_num))) (by norm_num))
  have three : 3 ≤ G^[2] g := add two (up one (by norm_num))
  have w074350 : g + 3 ≤ G^[3] g := add (up h0 (by norm_num)) three
  have w570428 : g + 2 ≤ G^[2] g := add (up h0 (by norm_num)) two
  have w809400 : d + (g + 3) ≤ G^[4] g := add (up w579870 (by norm_num)) w074350
  have w888237 : d + (g + 3) + (g + 2) ≤ G^[5] g := add w809400 (up w570428 (by norm_num))
  have w539055 : d + (g + 3) + (g + 2) + 2 ≤ G^[6] g := add w888237 (up two (by norm_num))
  have w892391 : d + (g + 3) + (g + 2) + 2 + 1 ≤ G^[7] g := add w539055 (up one (by norm_num))
  have hN' : N ≤ G^[19] g := hN.trans (add (up w892391 (by norm_num)) w394110)
  exact (mul (app hN') (up w477650 (by norm_num))).trans (hmono _ _ _ _ (by norm_num) le_rfl)

theorem w362341 {a d t g e w535527 : ℕ} {J γ w164232 w325772 : ℝ} (ha : a = g * (d * t * g + 1))
    (hg : 0 < g) (w074345 : 1 ≤ w535527) (w513829 : 0 < J) (hx : (d * γ + 1 / g) * J ≤ w164232) :
    (d * (a * γ + t * g + e * (w325772 / J)) + 1 / w535527) * J ≤ a * w164232 + e * (d * w325772) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have w394110 : (1 : ℝ) ≤ w535527 := by exact_mod_cast w074345
  have w535100 : (a : ℝ) * (1 / g) = d * t * g + 1 := by
    rw [ha]
    push_cast
    field_simp
  have w944725 : (d : ℝ) * (e * (w325772 / J)) * J = e * (d * w325772) := by
    field_simp
  have hW : 1 / (w535527 : ℝ) * J ≤ J := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hax := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) a)
  nlinarith

theorem w217813 {w641763 bs G' ρ J w627752 : ℝ} (hρ : 1 ≤ w641763 * ρ) (w495959 : 1 ≤ w641763) (hbs : 1 ≤ bs)
    (h : w641763 * bs ≤ G') (w970660 : 1 ≤ w627752) (w513829 : G' * w627752 ≤ J) :
    0 < ρ ∧ 1 ≤ J ∧ w627752 ≤ ρ * J ∧ bs ≤ ρ * J := by
  have w401770 : 0 < ρ := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans w495959) (not_lt.mp hn)]
  have w225683 : w641763 ≤ G' := (le_mul_of_one_le_right (zero_le_one.trans w495959) hbs).trans h
  have hG' : 1 ≤ G' := w495959.trans w225683
  refine ⟨w401770, (one_le_mul_of_one_le_of_one_le hG' w970660).trans w513829, ?_, ?_⟩
  · calc w627752 ≤ w627752 * (w641763 * ρ) := le_mul_of_one_le_right (zero_le_one.trans w970660) hρ
      _ = w641763 * w627752 * ρ := by ring
      _ ≤ G' * w627752 * ρ := by gcongr
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _
  · calc bs ≤ bs * (w641763 * ρ) := le_mul_of_one_le_right (zero_le_one.trans hbs) hρ
      _ = w641763 * bs * ρ := by ring
      _ ≤ G' * ρ := by gcongr
      _ ≤ G' * w627752 * ρ := by gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hG') w970660
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _

end w439130.w250134.w618655.w458500
