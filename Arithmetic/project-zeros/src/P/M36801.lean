module

public import P.M95856
public import P.M24480

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w524640
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v349236.w785909

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w989042 {x B : ℝ} (h : Real.log x ≤ B) : |x| ≤ Real.exp B := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos B).le
  · rw [← Real.exp_log_eq_abs hx]
    exact Real.exp_le_exp.mpr h

theorem w319648 (q d : ℕ) (hd : 0 < d) : q ≤ d * (q / d + 1) ∧ d * (q / d + 1) ≤ q + d := by
  have h1 := Nat.div_add_mod q d
  have h2 := Nat.mod_lt q hd
  rw [mul_add, mul_one]
  generalize d * (q / d) = t at h1 ⊢
  generalize q % d = s at h1 h2
  omega

theorem w027893 (u Ω P : ℕ) (hP : 1 < P) (w976298 : 1 ≤ Ω) (w729732 : Ω ≤ u) :
    ∃ a : ℕ, u ≤ Ω * P ^ a ∧ Ω * P ^ a ≤ P * u := by
  have hex : ∃ a : ℕ, u ≤ Ω * P ^ a :=
    ⟨u, (Nat.lt_pow_self hP : u < P ^ u).le.trans (le_mul_of_one_le_left (Nat.zero_le _) w976298)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    exact w729732.trans (le_mul_of_one_le_left (Nat.zero_le _) hP.le)
  · have w159613 : ¬ u ≤ Ω * P ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    have hs : Nat.find hex = Nat.find hex - 1 + 1 := by omega
    rw [hs, pow_succ, ← mul_assoc, mul_comm P u]
    exact Nat.mul_le_mul_right P (not_le.mp w159613).le

set_option maxHeartbeats 800000 in
theorem w921948 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m m' r q : ℕ), 1 ≤ m → m ≤ m' → 1 ≤ r → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n →
      w668408 E.w E.sc m q → E.v886155 m r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) →
      ∃ S : w923560, S.P = E.P ∧ S.υ = E.υ ∧ S.r = r ∧ q ≤ S.Ω ∧ (S.Ω : ℝ) - q ≤ (E.P : ℝ) ^ r ∧
        w668408 E.w E.sc m (S.N 0) ∧ w668408 E.w E.sc m S.Ω ∧ (∀ j ≤ r, w668408 E.w E.sc m' (S.N j)) ∧
        w668408 E.w E.sc m' S.w245590 ∧ (∀ j ≤ r, E.v886155 m r (S.N j)) ∧ E.v886155 m r S.Ω ∧ E.Υ * S.w245590 ≤ S.N r ∧
        E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.w245590 ∧ E.Υ * S.Ω ≤ S.w245590 ∧ S.N 0 * E.Υ ≤ E.top ∧
        (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2) := by
  refine ⟨7, ?_⟩
  intro E hE m m' r q hm hmm' hr w593262 w677183 hmn w223311 w930558 hqX
  obtain ⟨hS1, hS2, -⟩ := w930558
  have w460004 : 5 ≤ E.P := E.w982104
  have w094430 : 0 < E.P := by omega
  have hP1 : 1 < E.P := by omega
  have w332097 : (5 : ℝ) ≤ E.P := by exact_mod_cast w460004
  have w018441 : (1 : ℝ) < E.P := by linarith
  have w083329 : (0 : ℝ) < E.P := by linarith
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith
  have w518767 : 2 * E.Z ≤ E.Z ^ 2 := by nlinarith
  have w371036 : 0 < E.Υ := pow_pos w094430 _
  have w747623 : 1 ≤ E.Υ := w371036
  have w787792 : (E.Υ : ℝ) = (E.P : ℝ) ^ E.υ := by simp [w541013.Υ]
  have w451676 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast w747623
  have w705706 : 1 ≤ E.P ^ r := Nat.one_le_pow _ _ w094430
  have w406732 : E.P ^ r ≤ q := le_trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ w371036)) hS2
  have w094685 : 1 ≤ q := w705706.trans w406732
  set K : ℕ := ⌈E.Z ^ 2⌉₊ with w423438
  have w485425 : E.Z ^ 2 ≤ K := Nat.le_ceil _
  have hKr : (K : ℝ) ≤ E.Z ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have w862527 : Real.sqrt E.Z ≤ E.Z := by
    calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = E.Z := Real.sqrt_sq w019127
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hB : Real.exp (E.Z ^ 2) ≤ (E.P : ℝ) ^ K := by
    calc Real.exp (E.Z ^ 2) ≤ Real.exp (K : ℝ) := Real.exp_le_exp.mpr w485425
      _ = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (E.P : ℝ) ^ K :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) K
  have w713750 : (q : ℝ) ≤ Real.exp (E.Z ^ 2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) w451676).trans hqX
  have w469301 : q ≤ E.P ^ K := by
    have h : (q : ℝ) ≤ (E.P : ℝ) ^ K := w713750.trans hB
    exact_mod_cast h
  have w881476 : |E.sc.Y| ^ m' ≤ Real.exp (E.Z ^ 2) := by
    calc |E.sc.Y| ^ m' ≤ Real.exp (Real.sqrt E.Z) ^ m' :=
          pow_le_pow_left₀ (abs_nonneg _) (w989042 E.w003863) _
      _ = Real.exp (m' * Real.sqrt E.Z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by
          rw [sq]; exact mul_le_mul w677183 w862527 hs0 w019127)
  have hlo : |E.sc.lo| ≤ Real.exp (Real.sqrt E.Z) := w989042 E.w717163
  have w202142 : E.υ ≤ K + 1 := by
    have w384177 : E.sc.lo ^ 2 ≤ Real.exp (E.Z ^ 2) := by
      calc E.sc.lo ^ 2 = |E.sc.lo| * |E.sc.lo| := by rw [← sq_abs, sq]
        _ ≤ Real.exp (Real.sqrt E.Z) * Real.exp (Real.sqrt E.Z) :=
          mul_le_mul hlo hlo (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (Real.sqrt E.Z + Real.sqrt E.Z) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h1 : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) ^ (K + 1) := by
      calc (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.w059964
        _ ≤ E.P * (E.P : ℝ) ^ K := by gcongr; exact w384177.trans hB
        _ = (E.P : ℝ) ^ (K + 1) := by ring
    exact (pow_le_pow_iff_right₀ w018441).mp h1
  have w922055 : r ≤ K := by
    have h : (r : ℝ) ≤ K := by
      have : (r : ℝ) ≤ m' := by exact_mod_cast w593262
      linarith
    exact_mod_cast h
  have w983297 : |E.sc.lo| ≤ E.Υ := by
    have h2 : E.sc.lo ^ 2 ≤ E.Υ := by rw [w787792]; exact E.w512968
    rcases le_or_gt |E.sc.lo| 1 with h | h
    · linarith
    · calc |E.sc.lo| ≤ |E.sc.lo| ^ 2 := le_self_pow₀ h.le two_ne_zero
        _ = E.sc.lo ^ 2 := sq_abs _
        _ ≤ E.Υ := h2
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = q / E.P ^ r + 1 := ⟨_, rfl⟩
  have w398848 : 0 < w := by rw [hw]; exact Nat.succ_pos _
  obtain ⟨w480260, w490497⟩ := w319648 q (E.P ^ r) (by omega)
  rw [← hw] at w480260 w490497
  obtain ⟨Ω, w976298⟩ : ∃ Ω : ℕ, Ω = E.P ^ r * w := ⟨_, rfl⟩
  rw [← w976298] at w480260 w490497
  have w266254 : Ω ≤ 2 * q := by omega
  have w225238 : 1 ≤ Ω := w094685.trans w480260
  have w079573 : Ω ≤ E.P ^ (K + 1) := by
    calc Ω ≤ 2 * q := w266254
      _ ≤ E.P * E.P ^ K := Nat.mul_le_mul (by omega) w469301
      _ = E.P ^ (K + 1) := by ring
  have w252818 : E.Υ ≤ E.P ^ (K + 1) := Nat.pow_le_pow_right w094430 w202142
  obtain ⟨w245590, w679236⟩ : ∃ w245590 : ℕ,
      w245590 = ⌈max (|E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) ((E.Υ : ℝ) * Ω)⌉₊ := ⟨_, rfl⟩
  have w902307 : |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ w245590 :=
    w679236 ▸ (le_max_left _ _).trans (Nat.le_ceil _)
  have w013523 : (E.Υ : ℝ) * Ω ≤ w245590 := w679236 ▸ (le_max_right _ _).trans (Nat.le_ceil _)
  have w164892 : E.Υ * Ω ≤ w245590 := by exact_mod_cast w013523
  have w304639 : 1 ≤ w245590 := le_trans (Nat.mul_le_mul w747623 w225238) w164892
  have w112526 : w245590 ≤ E.P ^ (4 * K + 2) := by
    rw [w679236, Nat.ceil_le]
    have w583060 : (E.P : ℝ) ^ r ≤ (E.P : ℝ) ^ K := pow_le_pow_right₀ w018441.le w922055
    have w177771 : (E.Υ : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast w252818
    have w666350 : (Ω : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast w079573
    push_cast
    apply max_le
    · calc |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
          ≤ (E.P : ℝ) ^ K * (E.P : ℝ) ^ K * ((E.P : ℝ) ^ (K + 1)) ^ 2 := by
            gcongr
            exact w881476.trans hB
        _ = (E.P : ℝ) ^ (4 * K + 2) := by ring
    · calc (E.Υ : ℝ) * Ω ≤ (E.P : ℝ) ^ (K + 1) * (E.P : ℝ) ^ (K + 1) := by gcongr
        _ = (E.P : ℝ) ^ (2 * K + 2) := by ring
        _ ≤ (E.P : ℝ) ^ (4 * K + 2) := pow_le_pow_right₀ w018441.le (by omega)
  obtain ⟨a, w948882, w046457⟩ := w027893 (E.Υ * w245590) Ω E.P hP1 w225238
    ((le_mul_of_one_le_left (Nat.zero_le _) w747623).trans (w164892.trans (le_mul_of_one_le_left (Nat.zero_le _) w747623)))
  let S : w923560 := ⟨E.P, w, E.υ, a, r, w245590, by omega, w398848, hr, w304639⟩
  have w310109 : S.Ω = Ω := by rw [w976298]; rfl
  have w619914 : ∀ j, S.N j = Ω * E.P ^ (a + (r - j) * (E.υ + 1)) := fun j => by rw [← w310109]; rfl
  have w577039 : S.w245590 = w245590 := rfl
  have w911907 : K ^ 2 + 8 * K + 5 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : ((K ^ 2 + 8 * K + 5 : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      have h1 : (K : ℝ) ^ 2 ≤ (E.Z ^ 2 + 1) ^ 2 := pow_le_pow_left₀ hK0 hKr 2
      have hy : (1 : ℝ) ≤ E.Z ^ 2 := by linarith
      have w315725 : E.Z ^ 2 ≤ (E.Z ^ 2) ^ 2 := le_self_pow₀ hy two_ne_zero
      have h5 : (E.Z ^ 2) ^ 2 * 100 ≤ E.Z ^ 5 := by
        have : E.Z ^ 5 = (E.Z ^ 2) ^ 2 * E.Z := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left w512847 (by positivity)
      linarith
    exact_mod_cast h.trans (Nat.le_ceil _)
  have w838458 : S.N 0 * E.Υ ≤ E.top := by
    have w354342 : r * (E.υ + 1) ≤ K * (K + 2) := Nat.mul_le_mul w922055 (by omega)
    rw [w619914]
    calc Ω * E.P ^ (a + (r - 0) * (E.υ + 1)) * E.Υ
        = Ω * E.P ^ a * E.P ^ (r * (E.υ + 1)) * E.Υ := by rw [Nat.sub_zero, pow_add]; ring
      _ ≤ E.P * (E.Υ * w245590) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul w046457 (Nat.pow_le_pow_right w094430 w354342)) w252818
      _ ≤ E.P * (E.P ^ (K + 1) * E.P ^ (4 * K + 2)) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) := by
          gcongr
      _ = E.P ^ (K ^ 2 + 8 * K + 5) := by ring
      _ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := Nat.pow_le_pow_right w094430 w911907
  have w242969 : ∀ j, S.N j ≤ S.N 0 := fun j => by
    rw [w619914, w619914]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right w094430
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have w784251 : ∀ j, S.N r ≤ S.N j := fun j => by
    rw [w619914, w619914]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right w094430
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have w989983 : ∀ j, Ω ≤ S.N j := fun j => by
    rw [w619914]; exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ w094430)
  have w264011 : S.N 0 ≤ E.top := (le_mul_of_one_le_right (Nat.zero_le _) w747623).trans w838458
  have w271105 : E.Υ * w245590 ≤ S.N r := by
    rw [w619914, Nat.sub_self, zero_mul, add_zero]; exact w948882
  have w463900 : ∀ N : ℕ, 1 ≤ N → N ≤ E.top → (Fintype.card E.w.D : ℝ) * Real.log N ≤ E.sc.T := by
    intro N hN1 w744165
    have w624816 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have w937879 : (N : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
      have : N ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := w744165
      exact_mod_cast this
    have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have w011886 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos w083329 _) E.pow_le
    have w985095 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have w372620 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log E.P :=
      mul_nonneg w579870 (Real.log_nonneg w018441.le)
    have hu : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
    calc (Fintype.card E.w.D : ℝ) * Real.log N
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) w937879) w579870
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by
          rw [Real.log_pow]; ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le (w011886.trans w985095) w372620 (by positivity)
      _ ≤ E.Z ^ 7 := by
          linarith [mul_nonneg (mul_nonneg w019127 (by linarith : (0 : ℝ) ≤ E.Z ^ 5)) (by linarith : (0 : ℝ) ≤ E.Z - 2),
            le_mul_of_one_le_right w019127 hu]
      _ ≤ E.sc.T := hE.2.1
  have w253672 : w245590 ≤ E.top :=
    (le_mul_of_one_le_left (Nat.zero_le _) w747623).trans (w271105.trans ((w784251 0).trans w264011))
  have w972640 : E.sc.Y ^ m' * E.sc.lo ≤ w245590 := by
    have w597482 : 0 ≤ |E.sc.Y| ^ m' := pow_nonneg (abs_nonneg _) _
    have w680182 : (1 : ℝ) ≤ (E.P : ℝ) ^ r * E.Υ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w018441.le) w451676
    calc E.sc.Y ^ m' * E.sc.lo ≤ |E.sc.Y ^ m' * E.sc.lo| := le_abs_self _
      _ = |E.sc.Y| ^ m' * |E.sc.lo| := by rw [abs_mul, abs_pow]
      _ ≤ |E.sc.Y| ^ m' * E.Υ := mul_le_mul_of_nonneg_left w983297 w597482
      _ ≤ |E.sc.Y| ^ m' * E.Υ * ((E.P : ℝ) ^ r * E.Υ) :=
          le_mul_of_one_le_right (mul_nonneg w597482 (by positivity)) w680182
      _ = |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ w245590 := w902307
  have w590691 : ∀ N : ℕ, q ≤ N → N ≤ S.N 0 → E.v886155 m r N := fun N h1 h2 =>
    And.intro (hS1.trans (by exact_mod_cast h1)) (And.intro (hS2.trans h1)
      (Or.inl ((Nat.mul_le_mul_right _ h2).trans w838458)))
  refine ⟨S, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w838458, ?_⟩
  · rw [w310109]; exact w480260
  · rw [w310109]
    have : (Ω : ℝ) ≤ q + (E.P ^ r : ℕ) := by exact_mod_cast w490497
    push_cast at this
    linarith
  · exact And.intro (w223311.1.trans (by exact_mod_cast w480260.trans (w989983 0)))
      (w463900 _ (w094685.trans (w480260.trans (w989983 0))) w264011)
  · rw [w310109]
    exact And.intro (w223311.1.trans (by exact_mod_cast w480260))
      (w463900 _ w225238 ((w989983 0).trans w264011))
  · intro j _
    have w144688 : w245590 ≤ S.N j :=
      (le_mul_of_one_le_left (Nat.zero_le _) w747623).trans (w271105.trans (w784251 j))
    exact And.intro (w972640.trans (by exact_mod_cast w144688))
      (w463900 _ (w225238.trans (w989983 j)) ((w242969 j).trans w264011))
  · rw [w577039]
    exact And.intro w972640 (w463900 _ w304639 w253672)
  · intro j _
    exact w590691 _ (w480260.trans (w989983 j)) (w242969 j)
  · rw [w310109]
    exact w590691 _ w480260 (w989983 0)
  · rw [w577039]; exact w271105
  · rw [w577039]
    have hY : E.sc.Y ^ m' ≤ |E.sc.Y| ^ m' := (le_abs_self _).trans (abs_pow _ _).le
    calc E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
        ≤ |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)
      _ ≤ (w245590 : ℝ) := w902307
  · rw [w577039, w310109]; exact w164892
  · rw [w310109]
    have h2 : (Ω : ℝ) ≤ 2 * q := by exact_mod_cast w266254
    calc (Ω : ℝ) * E.Υ ≤ 2 * q * E.Υ := by gcongr
      _ = 2 * ((q : ℝ) * E.Υ) := by ring
      _ ≤ 2 * Real.exp (E.Z ^ 2) := by linarith

end w920300.w541013.w524640

end
