module
public import P.M76438

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace v887503
open w357961 w357961.w080701 w903466

theorem v601406.mono {w : w178017} {ω : v052466} {S l : ℝ} {e : ℝ → ℝ≥0} {q : ℕ} [NeZero q] {X X' E E' : ℝ}
    (h : v601406 w ω S l e q X E) (hX : X ≤ X') (hE : E ≤ E') : v601406 w ω S l e q X' E' := by
  obtain ⟨B, err, hH, hB, w032394⟩ := h
  exact ⟨B, err, hH, by linarith, by linarith⟩

theorem w562171 (b : ℕ) : Nat.sqrt (b ^ 6) * b = b ^ 4 := by
  have : b ^ 6 = b ^ 3 * b ^ 3 := by ring
  rw [this, Nat.sqrt_eq]; ring

namespace w192698
variable {w : w178017} {ω : v052466} {S G L l : ℝ} {b w930378 K : ℕ} (hs : w192698 w ω S G L l b w930378 K)
include hs

theorem w590814 : 0 ≤ Real.log b := le_trans zero_le_one hs.w876729

theorem w936157 : ((b ^ 4 : ℕ) : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
  have h := hs.w612931
  have h1 := hs.w572039
  have hS : S ^ 20 ≤ S ^ 42 := pow_le_pow_right₀ h1 (by norm_num)
  have hS0 : 0 ≤ S ^ 21 := by positivity
  have h2 : S ^ 42 ≤ (b : ℝ) ^ 2 := by
    have : S ^ 42 = (S ^ 21) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hS0 h 2
  have w604278 : (0 : ℝ) ≤ (b : ℝ) ^ 4 := by positivity
  push_cast
  have : (b : ℝ) ^ 6 = (b : ℝ) ^ 4 * (b : ℝ) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hS.trans h2) w604278

theorem v125779 [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : w496956 l e₀) {X₀ E₀ w234672 w778133 : ℝ} {R : ℕ}
    (w137266 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (w224482 : S ^ (1 / 4 : ℝ) ≤ S)
    (w755456 : 2 * l * S ^ (1 / 4 : ℝ) + w234672 ≤ l * S) (w148147 : w778133 ≤ S ^ (-(1 / 2) : ℝ))
    (w400209 : S ^ (-(1 / 2) : ℝ) ≤ 1) (hX : X₀ + 2 * R * hs.U ≤ w234672) (hE : E₀ + R * (12 / S) ≤ w778133)
    (h0 : v601406 w ω S l e₀ (b ^ 6) X₀ E₀) :
    ∀ r ≤ R, v601406 w ω S l ((w734125 K)^[r] e₀) (b ^ 6) (X₀ + 2 * r * hs.U) (E₀ + r * (12 / S)) := by
  have w416294 : 0 ≤ hs.U := by
    unfold U; have := hs.w257669; have := hs.w388409; positivity
  have hb1 := hs.w773154
  have w843998 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have w152817 : Real.log ((b ^ 4 : ℕ) : ℝ) = 4 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hlb := hs.w590814
  have w089110 : w323743 ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.w506614 (Nat.le_self_pow (by norm_num) b) (by rw [w843998]; linarith)
  have w065852 : w323743 ω S 1 (fun _ : Unit => b ^ 4) :=
    hs.w506614 (Nat.le_self_pow (by norm_num) b) (by rw [w152817]; linarith)
  intro r
  induction r with
  | zero => intro _; simpa using h0
  | succ r ih =>
    intro hr
    have w213212 := ih (by omega)
    have w800729 := he₀.iterate K r
    have hm := w206211 hs.w257669 w800729
    have hm0 := w547482 hs.w257669.le ((w734125 K)^[r] e₀)
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have w978978 : X₀ + 2 * r * hs.U + 2 * hs.U ≤ w234672 := by nlinarith
    have h12 : (0 : ℝ) ≤ 12 / S := by have := hs.w572039; positivity
    have w939143 : E₀ + r * (12 / S) + 12 / S ≤ w778133 := by nlinarith
    have hEpos : (0 : ℝ) ≤ 2 / S := by have := hs.w572039; positivity
    have w785179 : 2 / S + 10 / S = 12 / S := by ring
    have w754179 : (0 : ℝ) ≤ 10 / S := by have := hs.w572039; positivity
    have w418460 : w704323 l ((w734125 K)^[r] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm w137266 (by positivity) (by linarith [hs.w257669])]
    have h1 := hs.w239206 w800729 w089110 w065852 hs.w936157
      (by rw [w843998]; nlinarith [hs.w302504]) (by linarith) w213212
    have w347809 : w704323 l ((w734125 K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
        w704323 l ((w734125 K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) ≤ l * S := by
      have c := hs.w393081 w800729 (x := 2 * Real.log b) (by linarith) (by linarith)
      have hmb : 0 ≤ w704323 l ((w734125 K)^[r] e₀) * (2 * Real.log b) := mul_nonneg hm0 (by linarith)
      have : w704323 l ((w734125 K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
          w704323 l ((w734125 K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) =
          w704323 l ((w734125 K)^[r] e₀) * (6 * Real.log b) + (X₀ + 2 * r * hs.U) + 2 * S ^ 45 := by ring
      rw [this]; linarith
    have h2 := hs.w687438 (q := b ^ 6) (q₀ := b ^ 4) w800729 (Nat.pow_le_pow_right (by omega) (by norm_num))
      (by rw [w843998]; exact w137266)
      (by rw [w843998, w152817]; exact w347809)
      (by linarith) (w562171 b).symm h1
    rw [← Function.iterate_succ_apply' (w734125 K) r e₀] at h2
    refine h2.mono ?_ ?_
    · rw [w843998, w152817]
      have c1 := hs.w393081 w800729 (x := 6 * Real.log b - 4 * Real.log b) (by linarith) (by linarith)
      have c2 := hs.w646969 w800729
      push_cast
      linarith
    · push_cast; nlinarith

end w192698

instance w984661 {b q : ℕ} [NeZero b] [NeZero q] (j : ℕ) : NeZero (w329293 b q j) :=
  ⟨(Nat.one_le_iff_ne_zero.mp (w141268 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne b))
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) j))⟩

theorem w586111 {b q i : ℕ} (hb : 1 ≤ b) (w740289 : ∀ j < i, b ^ 4 ≤ w329293 b q j) :
    ∀ j ≤ i, w329293 b q j ≤ q := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have hj' := w740289 j (by omega)
    have w405475 := ih (by omega)
    rw [w610946]
    have w917417 : b * b ≤ w329293 b q j := le_trans (by nlinarith [Nat.one_le_pow 2 b hb]) hj'
    have h1 : b ≤ Nat.sqrt (w329293 b q j) := Nat.le_sqrt.mpr w917417
    calc Nat.sqrt (w329293 b q j) * b ≤ Nat.sqrt (w329293 b q j) * Nat.sqrt (w329293 b q j) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ w329293 b q j := Nat.sqrt_le _
      _ ≤ q := w405475

namespace w192698
variable {w : w178017} {ω : v052466} {S G L l : ℝ} {b w930378 K : ℕ} (hs : w192698 w ω S G L l b w930378 K)
include hs

theorem w842031 [NeZero b] {q : ℕ} [NeZero q] {i : ℕ} (w740289 : ∀ j < i, b ^ 4 ≤ w329293 b q j)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) {e' : ℝ → ℝ≥0} (w681963 : w496956 l e') {X₁ E₁ w234672 w778133 : ℝ}
    (w755456 : 2 * l * S ^ (1 / 4 : ℝ) + w234672 ≤ l * S) (w148147 : w778133 ≤ S ^ (-(1 / 2) : ℝ))
    (hX : X₁ + i * hs.U ≤ w234672) (hE : E₁ + i * (10 / S) ≤ w778133)
    (h0 : v601406 w ω S l e' (w329293 b q i) X₁ E₁) :
    ∀ t ≤ i, v601406 w ω S l ((w734125 K)^[t] e') (w329293 b q (i - t)) (X₁ + t * hs.U) (E₁ + t * (10 / S)) := by
  have w416294 : 0 ≤ hs.U := by
    unfold U; have := hs.w257669; have := hs.w388409; positivity
  have w754179 : (0 : ℝ) ≤ 10 / S := by have := hs.w572039; positivity
  have hb1 := hs.w773154
  have w094685 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle := w586111 hb1 w740289
  have w701380 : ∀ j ≤ i, Real.log (w329293 b q j) ≤ S ^ (1 / 4 : ℝ) := fun j hj => by
    have h1 : (1 : ℝ) ≤ w329293 b q j := by exact_mod_cast w141268 hb1 w094685 j
    exact le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle j hj)) hq
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have w213212 := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i - t = j + 1 := ⟨i - (t + 1), by omega⟩
    have hji : i - (t + 1) = j := by omega
    rw [hj] at w213212
    rw [hji]
    have w800729 := w681963.iterate K t
    have hm := w206211 hs.w257669 w800729
    have hm0 := w547482 hs.w257669.le ((w734125 K)^[t] e')
    have w733085 : (t : ℝ) + 1 ≤ i := by exact_mod_cast ht
    have w178899 : X₁ + t * hs.U + hs.U ≤ w234672 := by nlinarith
    have w553300 : E₁ + t * (10 / S) + 10 / S ≤ w778133 := by nlinarith
    have w867699 := w701380 (j + 1) (by omega)
    have w954464 : 0 ≤ Real.log (w329293 b q (j + 1)) := Real.log_nonneg (by
      exact_mod_cast w141268 hb1 w094685 (j + 1))
    have w418460 : w704323 l ((w734125 K)^[t] e') * Real.log (w329293 b q (j + 1)) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm w867699 w954464 (by linarith [hs.w257669])]
    have h2 := hs.w687438 (q := w329293 b q j) (q₀ := w329293 b q (j + 1)) w800729 (w740289 j (by omega))
      (w701380 j (by omega)) (by linarith) (by linarith) (w610946 b q j) w213212
    rw [← Function.iterate_succ_apply' (w734125 K) t e'] at h2
    refine h2.mono ?_ ?_
    · have c2 := hs.w646969 w800729
      push_cast
      linarith
    · push_cast; linarith

end w192698

namespace w192698
variable {w : w178017} {ω : v052466} {S G L l : ℝ} {b w930378 K : ℕ} (hs : w192698 w ω S G L l b w930378 K)
include hs

theorem v872073 [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : w496956 l e₀) {X₀ E₀ : ℝ} {N : ℕ}
    (h0 : v601406 w ω S l e₀ (b ^ 6) X₀ E₀) (q : ℕ) [NeZero q] (hbq : b ≤ q)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hN : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b)
    (w137266 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (w224482 : S ^ (1 / 4 : ℝ) ≤ S)
    (w755456 : 2 * l * S ^ (1 / 4 : ℝ) + (X₀ + (2 * N + 1) * hs.U) ≤ l * S)
    (w148147 : E₀ + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ)) (w400209 : S ^ (-(1 / 2) : ℝ) ≤ 1) :
    v601406 w ω S l ((w734125 K)^[N] e₀) q (X₀ + (2 * N + 1) * hs.U) (E₀ + (12 * N + 2) / S) := by
  have w416294 : 0 ≤ hs.U := by
    unfold U; have := hs.w257669; have := hs.w388409; positivity
  have hS1 := hs.w572039
  have hS0 : 0 < S := by linarith
  have hb1 := hs.w773154
  have w094685 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlb := hs.w590814
  obtain ⟨i, w999028, w387345, w619423⟩ := w936758 hb1 w094685 hN
  set R := N - i with hR
  have w266954 : (R : ℝ) + i = N := by
    have : R + i = N := by omega
    exact_mod_cast this
  have w221876 : (0 : ℝ) ≤ R := by positivity
  have w802658 : (0 : ℝ) ≤ i := by positivity
  have w847125 := hs.v125779 he₀ (R := R) w137266 w224482 w755456 w148147 w400209 (by nlinarith) (by
      have : (R : ℝ) * (12 / S) ≤ (12 * N + 2) / S := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]; nlinarith
      linarith) h0 R le_rfl
  have hle := w586111 hb1 w619423
  have w788307 : (1 : ℝ) ≤ w329293 b q i := by exact_mod_cast w141268 hb1 w094685 i
  have w261765 : Real.log (w329293 b q i) ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle i le_rfl)) hq
  have w114860 : b ≤ w329293 b q i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa [w722096] using hbq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := w218232 (w619423 j (by omega))
      exact le_trans (Nat.le_self_pow (by norm_num) b) this
  have w843998 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have w089110 : w323743 ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.w506614 (Nat.le_self_pow (by norm_num) b) (by rw [w843998]; linarith)
  have w731684 : w323743 ω S 1 (fun _ : Unit => w329293 b q i) := hs.w506614 w114860 (by linarith)
  have w985840 : (w329293 b q i : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    have h4 : (w329293 b q i : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast w387345.le
    have := hs.w936157
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  have w909887 := he₀.iterate K R
  have hm := w206211 hs.w257669 w909887
  have hm0 := w547482 hs.w257669.le ((w734125 K)^[R] e₀)
  have w418460 : w704323 l ((w734125 K)^[R] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
    nlinarith [mul_le_mul hm w137266 (by positivity) (by linarith [hs.w257669])]
  have hXR : X₀ + 2 * R * hs.U + hs.U + i * hs.U ≤ X₀ + (2 * N + 1) * hs.U := by nlinarith
  have h12 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) ≤ (12 * N + 2) / S := by
    have e1 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) = (12 * R + 2 + 10 * i) / S := by ring
    rw [e1, div_le_div_iff_of_pos_right hS0]; nlinarith
  have w994635 : (0 : ℝ) ≤ (R : ℝ) * (12 / S) := by positivity
  have w996858 : (0 : ℝ) ≤ (i : ℝ) * (10 / S) := by positivity
  have w056908 : (0 : ℝ) ≤ 2 / S := by positivity
  have w800729 := hs.w239206 w909887 w089110 w731684 w985840 (by rw [w843998]; nlinarith [hs.w302504])
    (by linarith) w847125
  have w778641 : 0 ≤ Real.log (w329293 b q i) := Real.log_nonneg w788307
  have w663932 : Real.log (w329293 b q i) ≤ Real.log ((b ^ 6 : ℕ) : ℝ) := by
    have w006114 : ((b ^ 4 : ℕ) : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Real.log_le_log (by linarith) (le_trans (by exact_mod_cast w387345.le) w006114)
  have w128125 := hs.w393081 w909887 (x := Real.log ((b ^ 6 : ℕ) : ℝ) - Real.log (w329293 b q i))
    (by linarith) (by rw [w843998] at w663932 ⊢; linarith)
  have w831995 := w800729.mono (X' := X₀ + 2 * R * hs.U + hs.U) (E' := E₀ + R * (12 / S) + 2 / S) (by linarith) le_rfl
  have w005232 := hs.w842031 w619423 hq w909887 (w234672 := X₀ + (2 * N + 1) * hs.U) (w778133 := E₀ + (12 * N + 2) / S) w755456 w148147
    (by linarith) (by linarith) w831995 i le_rfl
  rw [Nat.sub_self] at w005232
  have w147230 : v601406 w ω S l ((w734125 K)^[i] ((w734125 K)^[R] e₀)) q (X₀ + 2 * R * hs.U + hs.U + i * hs.U)
      (E₀ + R * (12 / S) + 2 / S + i * (10 / S)) := w005232
  rw [← Function.iterate_add_apply] at w147230
  have w911876 : i + R = N := by omega
  rw [w911876] at w147230
  exact w147230.mono (by linarith) (by linarith)

end w192698

end v887503
end w883580
