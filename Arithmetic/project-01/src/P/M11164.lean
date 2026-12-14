import P.M04220
import P.M59406
import P.M96933
import P.M06192
import P.M20321
import P.M39212

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w125520
open v747052 v747052.Sub w439130.w906888.v602443.w514021.v262492

variable (A : v166225) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w296820 (t : Matrix κ ι A.v129527) {X Y : (A.v132842 ℓ).T.tov747052.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem w395745 (s : Matrix μ κ A.v129527) (t : Matrix κ ι A.v129527) : v341367 (s * t) = v341367 s * v341367 t :=
  Matrix.map_mul (f := algebraMap A.v129527 A.F)

omit [Fintype ι] in
theorem w889712 [DecidableEq ι] : v341367 (1 : Matrix ι ι A.v129527) = 1 := by
  ext i j
  simp only [v341367, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem w044637 [DecidableEq ι] (c : A.v129527) :
    v341367 (c • (1 : Matrix ι ι A.v129527)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [v341367, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem w981968 (t : Matrix κ ι ℤ) : v341367 (w837720 (𝓞 A.F) t) = w837720 A.F t := by
  ext i j
  simp [v341367, w837720]

theorem v632489 [DecidableEq ι] (X : (A.v132842 ℓ).T.tov747052.Sub ι) : A.B.op ℓ (1 : Matrix ι ι A.v129527) X = X := by
  have e := A.B.w687794 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show w837720 (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    v747052.Sub.v117787] at e

theorem w669019 [DecidableEq ι] {t t' : Matrix ι ι A.v129527} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.w199037 ℓ (S.map (v341367 t)) = A.B.op ℓ t (A.B.w199037 ℓ S) := by
  refine le_antisymm ?_ (A.B.w432884 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.w199037 ℓ (S.map (v341367 t)) = A.B.op ℓ t (A.B.op ℓ t' (A.B.w199037 ℓ (S.map (v341367 t)))) := by
        rw [← A.B.op_mul, h', v632489]
    _ ≤ A.B.op ℓ t (A.B.w199037 ℓ ((S.map (v341367 t)).map (v341367 t'))) := w296820 A ℓ t (A.B.w432884 ℓ t' _)
    _ = A.B.op ℓ t (A.B.w199037 ℓ S) := by
        rw [v747052.Sub.v708928, ← w395745, h, w889712, v747052.Sub.v117787]

theorem w087010 (e : ℕ) : w904492.w271316 (1 : A.v129527) 0 e = w837720 (𝓞 A.F) (w904492.w271316 (1 : ℤ) 0 e) := by
  ext i j
  simp only [w904492.w271316, w837720, Matrix.map_apply]
  split_ifs <;> simp

theorem w049431 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ, r * w904492.w271316 (1 : ℤ) 0 e = 1 :=
  w904492.w915827 isCoprime_one_left e

theorem w217712 (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.w199037 ℓ (Y.map (v341367 (w904492.w271316 (1 : A.v129527) 0 e))) = (A.B.w199037 ℓ Y).map (w904492.w271316 (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := w049431 e
  rw [w087010, w981968]
  exact w439130.w906888.v602443.w237942.w164430.w115016 A ℓ hr Y

theorem w188078 (hM : w218066) {s Q : A.v129527} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.v129527) (w w' : Matrix (Fin e) (Fin e) A.v129527),
      u' * u = 1 ∧ w' * w = 1 ∧ w904492.w271316 Q (-s) e = u' * (w904492.w271316 (1 : A.v129527) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.v129527 s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem w068487 (hM : w218066) {s Q : A.v129527} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.w199037 ℓ (S.map (v341367 (w904492.w271316 Q (-s) e))) = A.B.op ℓ (w904492.w271316 Q (-s) e) (A.B.w199037 ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := w188078 A hM hc e
  rw [hl, w395745, w395745, ← v747052.Sub.v708928, ← v747052.Sub.v708928,
    w669019 A ℓ (mul_eq_one_comm.1 hu), w217712, w669019 A ℓ hw,
    ← A.B.w687794, ← w087010, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem w360897 (hM : w218066) (hL : w526667 A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.v776336 q n) {s Q : A.v129527} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.w689796 q (S.map (v341367 (w904492.w271316 Q (-s) e))) n = A.B.w689796 q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := w188078 A hM hc e
  obtain ⟨r, hr⟩ := w049431 e
  rw [hl, w395745, w395745, ← v747052.Sub.v708928, ← v747052.Sub.v708928,
    hL.w650114 q u' u _ n (mul_eq_one_comm.1 hu) hn, w585747.w689796, w217712,
    v556251.w056119 hr (A.B.w087250 q _).1 n.pt.2, ← w585747.w689796, hL.w650114 q w w' S n hw hn]


omit [Fintype ι] in
theorem w225191 [DecidableEq ι] (c : ℤ) :
    w837720 (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.v129527) • (1 : Matrix ι ι A.v129527) := by
  ext i j
  simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w192228 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.v129527} {r : Matrix (Fin e) (Fin (e + 1)) A.v129527} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.v129527) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (v341367 l)).map (v341367 r) = S := by
  have hu : IsUnit ((((Q : A.v129527) ^ e : A.v129527) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [v747052.Sub.v708928, ← w395745, hr, w044637, v747052.Sub.w583701 hu, v747052.Sub.v117787]

theorem w587067 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.v129527} {r : Matrix (Fin e) (Fin (e + 1)) A.v129527}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.v129527) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (v341367 l) ⊓ v747052.Sub.v663963 (v341367 r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.v129527) ^ e : A.v129527) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← v747052.Sub.w394889, v747052.Sub.v915491, ← w395745, hr, w044637,
    v747052.Sub.w956577 hu, v747052.Sub.w814341, inf_bot_eq, v747052.Sub.v985778]

theorem w794961 (hM : w218066) {s : A.v129527} {Q : ℕ} (hQ : 0 < Q) (hc : IsCoprime s (Q : A.v129527)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.v129527} (hr : r * w904492.w271316 (Q : A.v129527) (-s) e = (Q : A.v129527) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.w901952 ℓ r (S.map (v341367 (w904492.w271316 (Q : A.v129527) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * w322504.w553964 S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := w163343.w918867 A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (w289298 A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [v747052.Sub.v117787, show w837720 A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, v747052.Sub.v117787] at hk
  rw [w585747.w901952, w192228 A hQ hr, w068487 A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.v129527) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.v129527) by push_cast; rfl, ← w225191, A.B.w687794,
    A.B.w282760 ℓ _ (A.B.w087250 ℓ S).1.1 _ hq]
  exact hk

def w943650 (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem w257163 {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ w943650 Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (w000981 ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

theorem w008938 {s : A.v129527} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.v129527}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.v129527) ^ (e - 1 - a)) : w168457 x ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ w146387) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.v129527) ^ (e - 1 - a) : A.v129527) : A.F) = ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤ (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc w168457 x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem w724273 (S : A.M.Sub ι) : w322504.w553964 S ≤ Fintype.card ι := by
  have h := w322504.w367611.monotone (le_top : S ≤ ⊤)
  rwa [w322504.w038050, A.v296260, mul_one] at h

end w125520

open w125520 in
theorem w736127 : w125520 := by
  intro hM hD A q n s Q e S w770440 hn hQ hc hs hS
  obtain ⟨r, hr, w023342⟩ := hD A.v129527 s (Q : A.v129527) e
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w146387)
  obtain ⟨-, K⟩ := w770440.2 r (S.map (v341367 (w904492.w271316 (Q : A.v129527) (-s) e))) _ (w943650 Q)
    (v747052.v968609.map _ hS) hc0 fun k i => w008938 A hQ hs (w023342 k i)
  have hsum : ∑ ℓ ∈ w943650 Q, Real.log ℓ *
      (A.B.w901952 ℓ r (S.map (v341367 (w904492.w271316 (Q : A.v129527) (-s) e)))).toReal = e * Real.log Q * w322504.w553964 S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.w901952 ℓ r (S.map (v341367 (w904492.w271316 (Q : A.v129527) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * w322504.w553964 S := fun ℓ => by
      rw [w794961 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, w257163 hQ]
  rw [w587067 A hQ hr, w192228 A hQ hr, (w439130.w906888.v602443.w514021.v262492.w511907 A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold w653858 w673537
  rw [w360897 A hM w770440.1 hn hc]
  have hlg := w724273 A S
  rw [Fintype.card_fin] at hlg
  have w337848 := w322504.w847496 S
  have hσ : 0 ≤ w155948 A.F := by unfold w155948; positivity
  have w463900 := Real.log_nonneg w146387
  have hmid : w322504.w553964 S * Real.log Q ≤ e * Real.log Q * w322504.w553964 S - w322504.w553964 S * (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : w322504.w553964 S = 0 := le_antisymm (by simpa using hlg) w337848
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : w322504.w553964 S * w155948 A.F ≤ e * w155948 A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end w439130.w906888.w682013.v992012
