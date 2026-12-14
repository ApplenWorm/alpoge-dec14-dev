module
public import P.M74610
public import P.M98102
import P.M87564

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w358540

theorem w745615 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 1000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have w966046 : 0 < X := by linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hd : 0 < 1 / (8 * X) * Λ := by positivity
  rw [div_le_iff₀ hd]
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h7 : 0 < X ^ 7 := by positivity
  have key : 64000 * X ^ 7 ≤ X ^ 10 := by
    have e : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h3) h7.le
  have e2 : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  have w694113 : 1000 * X ^ 6 * (64 * X) = 64000 * X ^ 7 := by ring
  have w911673 : N * (64 * X) ≤ 1000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  linarith

theorem w846248 {K : Type} [Field K] (P : ℕ) [CharP K P] {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    (((y : ZMod (P ^ m)).val : ℕ) : K) = (y : K) := by
  rw [ZMod.val_natCast, CharP.natCast_eq_natCast K P]
  exact Nat.mod_mod_of_dvd y (dvd_pow_self P (by omega))

theorem w741341 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, w025540 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [w025540], by omega⟩
  · exact ⟨-c, by simp [w025540], by simp⟩
  · exact ⟨0, by simp [w025540], by omega⟩
  · exact ⟨1, by simp [w025540], by omega⟩

theorem w361188 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

theorem w294838 (c : ℤ) : w025540 ((c : ℤ) : 𝓞 L) 0 0 = 1 ∧ w025540 ((c : ℤ) : 𝓞 L) 0 1 = -(c : 𝓞 L) ∧
    w025540 ((c : ℤ) : 𝓞 L) 1 0 = 0 ∧ w025540 ((c : ℤ) : 𝓞 L) 1 1 = 1 := by
  simp [w025540]

theorem w336364 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem w065816 {K : Type} [Field K] (f : 𝓞 L →+* K) (c : ℤ) :
    w546321 f (w025540 ((c : ℤ) : 𝓞 L)) (w904492.v749107 (((c : K)) : OnePoint K)) = 0 := by
  simp [w546321, w025540, w904492.v749107]


theorem v818318 {k w283858 R B T w809109 w930378 w752463 Hn hu w421579 : ℝ} (hk : 3 ≤ k) (w201026 : w283858 = 0 ∨ 1 ≤ w283858) (w223526 : w283858 ≤ R)
    (hB0 : 0 ≤ B) (hT : 1 ≤ T) (w916902 : w809109 ≤ T) (w214987 : 0 ≤ w930378) (w515693 : 1 ≤ w752463) (hcard : w930378 * w752463 ≤ T)
    (w220145 : 1 ≤ Hn) (w834194 : Real.log Hn ≤ 2 * T + 1) (hu0 : 0 ≤ hu) (huH : hu ≤ Hn)
    (w935674 : w421579 = (k + 2) * (R + B + T + 100)) :
    300 ≤ w421579 ∧ k * w283858 ≤ w421579 ∧ k * B ≤ w421579 ∧ B ≤ w421579 ∧ w809109 ≤ w421579 ∧ 2 * R + 1 ≤ w421579 ∧ w930378 ≤ w421579 ∧
      Real.log (2 * Hn * k * w283858) ≤ w421579 ∧ 0 ≤ Real.log (2 * Hn * k * w283858) ∧
      Real.log (2 * (Hn + hu) * (k * w283858 + 1)) ≤ w421579 ∧ 0 ≤ Real.log (2 * (Hn + hu) * (k * w283858 + 1)) := by
  have w355498 : 0 ≤ w283858 := by rcases w201026 with h | h <;> linarith
  have w221876 : 0 ≤ R := w355498.trans w223526
  have w404670 : 0 ≤ T := by linarith
  have w942730 : 0 < k := by linarith
  have w578897 : 1 ≤ k := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R + B + T + 100 := ⟨_, rfl⟩
  have w949441 : w421579 = k * A + 2 * A := by rw [w935674, hA]; ring
  have hA1 : 100 ≤ A := by rw [hA]; linarith
  have w976842 : k ≤ k * A := le_mul_of_one_le_right w942730.le (by linarith)
  have w021642 : A ≤ k * A := le_mul_of_one_le_left (by linarith) w578897
  have w079252 : k * w283858 ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) w942730.le
  have w892758 : k * B ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) w942730.le
  have hTS : T ≤ w421579 := by linarith
  have w623329 : w930378 ≤ T := by
    have := le_mul_of_one_le_right w214987 w515693
    linarith
  have w740734 : 0 < Hn := by linarith
  have w302950 : 0 ≤ k * w283858 := mul_nonneg w942730.le w355498
  have hX1 : 0 < k * w283858 + 1 := by linarith
  have w606593 : 1 ≤ Hn + hu := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rcases w201026 with h0 | w631676
    · rw [h0]
      simp only [mul_zero, Real.log_zero]
      linarith
    · rw [Real.log_mul (mul_pos (mul_pos two_pos w740734) w942730).ne' (by linarith : (0 : ℝ) < w283858).ne',
        Real.log_mul (mul_pos two_pos w740734).ne' w942730.ne', Real.log_mul two_ne_zero w740734.ne']
      have w265582 := Real.log_le_sub_one_of_pos w942730
      have w797567 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < w283858 by linarith)
      linarith [Real.log_two_lt_d9]
  · rcases w201026 with h0 | w631676
    · rw [h0]; simp
    · have h2 : (1 : ℝ) ≤ 2 * Hn := by linarith
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 w578897) w631676)
  · have hpos : 0 < 2 * (Hn + hu) * (k * w283858 + 1) := mul_pos (mul_pos two_pos (by linarith)) hX1
    have hle : 2 * (Hn + hu) * (k * w283858 + 1) ≤ 4 * Hn * (k * w283858 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hX1.le
    refine (Real.log_le_log hpos hle).trans ?_
    rw [Real.log_mul (mul_pos (by norm_num) w740734).ne' hX1.ne', Real.log_mul (by norm_num) w740734.ne']
    have w285968 : Real.log 4 ≤ 2 := by
      have w033666 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have w797567 := Real.log_le_sub_one_of_pos hX1
    linarith
  · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem w001194 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) (a : 𝓞 L) :
    ∃ s : ℤ, ((s : ℤ) : ZMod ((P : ℕ) ^ n)) = w.w293067 P n a ∧ ((s : ℤ) : w637941 P) = w.ι P hP a := by
  refine ⟨(((w.w834790 P hP (n + 1) a).val : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, w.w088361 P hP n a, w.w191849 hP]
  · rw [w.w850014 P hP a, Int.cast_natCast]
    have key : ∀ m : ℕ, (((w.w834790 P hP (m + 1) a).val : ℕ) : w637941 P) =
        (((w.w834790 P hP 1 a).val : ℕ) : w637941 P) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← w.w088361 P hP (m + 1) a]
        exact (w846248 (P : ℕ) (by omega) _).symm
    exact key n

theorem w860125 {h T : ℝ} (h0 : 0 ≤ h) (hT : Real.log (1 + h) ≤ T) :
    Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
  have h1 : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + h) := by
    push_cast
    linarith [Nat.ceil_lt_add_one h0]
  have hpos : (0 : ℝ) < ((⌈h⌉₊ + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (1 + h)) := Real.log_le_log hpos h1
    _ = Real.log 2 + Real.log (1 + h) := Real.log_mul two_ne_zero (by linarith)
    _ ≤ T + 1 := by linarith [Real.log_two_lt_d9]

theorem w014284 {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ) {T : ℝ} (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) :
    Real.log ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) ≤ T := by
  obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
  have e : ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) = 1 + |(c v : ℝ)| := by
    rw [w573381]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  rw [e]
  exact w463900 v

theorem w778085 {c S r X : ℝ} (hc : c ≤ S) (hr0 : 0 ≤ r) (hr : r ≤ S) (w966046 : 0 ≤ X) (hX : X ≤ S) :
    c * r ^ 2 * X ≤ S ^ 4 := by
  have hS : 0 ≤ S := hr0.trans hr
  have hsq : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h1 : r ^ 2 * X ≤ S ^ 2 * S := mul_le_mul hsq hX w966046 (sq_nonneg _)
  have h2 : c * (r ^ 2 * X) ≤ S * (r ^ 2 * X) := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) w966046)
  have h3 : S * (r ^ 2 * X) ≤ S * (S ^ 2 * S) := mul_le_mul_of_nonneg_left h1 hS
  have e : S * (S ^ 2 * S) = S ^ 4 := by ring
  have e' : c * r ^ 2 * X = c * (r ^ 2 * X) := by ring
  linarith

end w358540

end w883580.Field.v690086
