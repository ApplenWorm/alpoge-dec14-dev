module
public import P.M14558

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580.Field.v690086.w028429
open w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w510302 {w : w178017 L} {c c' w879939 cH m : ℕ} {q₀ : Nat.Primes} (P : w022612 w c c' w879939 cH m q₀)
    (hc : 1 ≤ c) :
    1 ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧
      ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧ Real.log (((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ ∧
      ((q₀ : ℕ) : ℝ) ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ Real.exp (P.Lp * P.g.η) ≤ ((q₀ : ℕ) : ℝ) ∧
      (P.Lp : ℝ) * P.g.η ≤ P.ℓ ∧
      Real.exp (P.g.K * P.g.η) ≤ Real.exp (P.Lp * P.g.η) * Real.exp (P.Lp * P.g.η) ∧
      Real.exp (P.g.K * P.g.η) ≤ P.sc.T ∧ 4 * Real.log (m : ℝ) ≤ P.ℓ ∧ (m : ℝ) ≤ P.sc.T ∧
      (∀ n ≤ 2 * m, P.w255117 n ≤ P.w875734) ∧ 1 ≤ P.w875734 ∧
      (Fintype.card w.D : ℝ) * Real.log (P.w875734 : ℝ) ≤ P.sc.T ∧ 0 < P.N₀ ∧ P.N₀ ≤ P.w875734 ∧
      Real.log (P.N₀ : ℝ) ≤ m * P.ℓ ^ 2 ∧ P.g.η * m ≤ 1 ∧ (P.g.K : ℝ) * P.g.η ≤ 2 * P.ℓ ∧
      (Fintype.card w.D : ℝ) * (m * P.ℓ ^ 2) ≤ m * P.ℓ ^ 3 ∧ Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * P.ℓ ∧
      0 ≤ w.w809109 ∧ 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * P.ℓ / m := by
  have w304552 : (2 : ℝ) ≤ m := P.w698387.trans P.w740741
  have hm0 : (0 : ℝ) < m := by linarith only [w304552]
  have hη := P.g.w890138
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have w094685 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have w122429 : (0 : ℝ) ≤ P.ℓ := by linarith [P.w698387]
  have w372449 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  set ℓ := P.ℓ with hℓ
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with w012822
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with w512847
  have w404670 : 100 ≤ T := P.sc.w487912
  have hqm : (q₀ : ℝ) ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith only [w304552])
  have w774880 : (q₀ : ℝ) ≤ Z := hqm.trans (le_self_pow₀ (by linarith) (by norm_num))
  have w081952 : 1 ≤ Z := w094685.trans w774880
  have w233427 : (4 * Z) ^ Fintype.card w.D ≤ T := P.w106949
  have w377028 : 4 * Z ≤ T := (le_self_pow₀ (by linarith) w372449.ne').trans w233427
  have hZT : Z ≤ T := by linarith only [w377028, w081952]
  have w154330 : Real.log T ≤ ℓ := P.w394508
  have w985095 : Real.log Z ≤ ℓ := (Real.log_le_log (by linarith) hZT).trans w154330
  have w132218 : vr ≤ (q₀ : ℝ) := by
    have h := P.w614845
    have : (q₀ : ℝ) * (1 - 1 / T) ≤ q₀ := by
      have : 0 ≤ 1 / T := by positivity
      nlinarith only [this, w094685]
    linarith only [h, this]
  have w218792 : (P.Lp : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.Lp : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) (w132218.trans (w774880.trans hZT))).trans w154330
  have w757985 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [w012822, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.w755441
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have w563410 : (q₀ : ℝ) * q₀ ≤ Z := by
    have : (q₀ : ℝ) * q₀ ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) * ((q₀ : ℝ) * (m : ℝ) ^ 2) :=
      mul_le_mul hqm hqm (by linarith) (by linarith)
    rw [w512847, sq]; exact this
  have w040200 : Real.exp (P.g.K * P.g.η) ≤ T := by
    have : vr * vr ≤ (q₀ : ℝ) * q₀ := mul_le_mul w132218 w132218 (by positivity) (by linarith)
    linarith only [w757985, this, w563410, hZT]
  have w886510 : (m : ℝ) ^ 4 ≤ Z := by
    have e : (m : ℝ) ^ 2 ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) w094685
    have : (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 := by ring
    rw [this, w512847]; exact pow_le_pow_left₀ (by positivity) e 2
  have w220255 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have := (Real.log_le_log (by positivity) w886510).trans w985095
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have w459353 : (m : ℝ) ≤ T := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith only [this, w886510, hZT]
  have w401894 : ∀ n ≤ 2 * m, P.w255117 n ≤ P.w875734 := by
    intro n hn
    rw [P.w228705, P.w387922, P.w387922]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (P.w318824 n hn)))
  have w961026 : 1 ≤ P.w875734 := by rw [P.w228705]; exact P.w390469 _
  have w117756 : (Fintype.card w.D : ℝ) * Real.log (P.w875734 : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left P.w388802 (by positivity)).trans P.w048968
  have w231105 : 0 < P.N₀ := by rw [P.w026254]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast w231105
  have w325514 : P.N₀ ≤ P.w875734 := by
    have h := P.w390469 (2 * m)
    rw [P.w228705, P.w387922]; rw [P.w387922] at h
    exact Nat.le_of_dvd h ⟨w.m0 * 2 ^ P.e (2 * m) * P.v₁, by ring⟩
  have w160814 : Real.log (P.N₀ : ℝ) ≤ m * ℓ ^ 2 :=
    (Real.log_le_log (by linarith only [hN1]) (by exact_mod_cast w325514)).trans P.w388802
  have w523214 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.w118387 hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have w491383 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.w755441
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, w218792]
  have w172296 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ m * ℓ ^ 3 := by
    have hdl : (Fintype.card w.D : ℝ) ≤ ℓ := w.w949725.w242273.trans P.w490487
    calc (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ ℓ * (m * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hdl (by positivity)
      _ = m * ℓ ^ 3 := by ring
  have hlq : Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * ℓ := by
    have := (Real.log_le_log (by linarith only [w094685]) P.w993878).trans w154330
    linarith only [this, w122429]
  have w628739 : 0 ≤ w.w809109 := by have := w.w949725.hundred; linarith only [this]
  have hY : 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [w220255, P.w698387]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 64 * c)
    nlinarith only [this, hc1, w122429]
  exact ⟨w081952, w377028, hZT, w985095, w774880, w132218, w218792, w757985, w040200, w220255, w459353, w401894, w961026, w117756, w231105, w325514, w160814,
    w523214, w491383, w172296, hlq, w628739, hY⟩

theorem w479966 {w : w178017 L} {c c' w879939 cH m : ℕ} {q₀ : Nat.Primes} (P : w022612 w c c' w879939 cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.w875734 = P.w255117 n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.w255117 n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (w879939 : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.w255117 n : ℝ) ∧ Real.log (P.w255117 n : ℝ) ≤ Real.log (P.w875734 : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w401894, -, -, w231105, -⟩ := w510302 P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨Real.log_nonneg (by exact_mod_cast P.w390469 n),
    Real.log_le_log (by exact_mod_cast P.w390469 n) (by exact_mod_cast w401894 n hn)⟩⟩
  · rw [P.w228705, P.w387922, P.w387922]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.w318824 _ hn)
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  · have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast w231105
    have h := P.w390469 n
    rw [P.w387922] at h
    have w960645 : 0 < w.m0 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have w934044 : 0 < P.v₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have w912459 : 0 < (w.m0 : ℝ) * 2 ^ P.e n * P.v₁ :=
      mul_pos (mul_pos (by exact_mod_cast w960645) (by positivity)) (by exact_mod_cast w934044)
    rw [P.w387922]; push_cast
    rw [show (w.m0 : ℝ) * P.N₀ * 2 ^ P.e n * P.v₁ = P.N₀ * (w.m0 * 2 ^ P.e n * P.v₁) by ring,
      Real.log_mul (ne_of_gt (by linarith only [hN1])) w912459.ne']
    have := P.w181980 _ hn
    linarith only [this]

end w883580.Field.v690086.w028429
