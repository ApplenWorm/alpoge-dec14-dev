import P.M18619
import P.M72714
import P.M33068
import P.M80518
import P.M39212

section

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
theorem w395745 (s : Matrix μ κ A.v129527) (t : Matrix κ ι A.v129527) : v341367 (s * t) =
    v341367 s * v341367 t :=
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

theorem v632489 [DecidableEq ι] (X : (A.v132842 ℓ).T.tov747052.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.v129527) X = X := by
  have e := A.B.w687794 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show w837720 (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    v747052.Sub.v117787] at e

theorem w669019 [DecidableEq ι] {t t' : Matrix ι ι A.v129527} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.w199037 ℓ (S.map (v341367 t)) = A.B.op ℓ t (A.B.w199037 ℓ S) := by
  refine le_antisymm ?_ (A.B.w432884 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.w199037 ℓ (S.map (v341367 t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.w199037 ℓ (S.map (v341367 t)))) := by
        rw [← A.B.op_mul, h', v632489]
    _ ≤ A.B.op ℓ t (A.B.w199037 ℓ ((S.map (v341367 t)).map (v341367 t'))) :=
        w296820 A ℓ t (A.B.w432884 ℓ t' _)
    _ = A.B.op ℓ t (A.B.w199037 ℓ S) := by
        rw [v747052.Sub.v708928, ← w395745, h, w889712, v747052.Sub.v117787]

theorem w087010 (e : ℕ) : w904492.w271316 (1 : A.v129527) 0 e =
    w837720 (𝓞 A.F) (w904492.w271316 (1 : ℤ) 0 e) := by
  ext i j
  simp only [w904492.w271316, w837720, Matrix.map_apply]
  split_ifs <;> simp

theorem w049431 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * w904492.w271316 (1 : ℤ) 0 e = 1 :=
  w904492.w915827 isCoprime_one_left e

theorem w217712 (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.w199037 ℓ (Y.map (v341367 (w904492.w271316 (1 : A.v129527) 0 e))) =
        (A.B.w199037 ℓ Y).map (w904492.w271316 (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := w049431 e
  rw [w087010, w981968]
  exact w439130.w906888.v602443.w237942.w164430.w115016 A ℓ hr Y

theorem w188078 (hM : w218066) {s Q : A.v129527} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.v129527) (w w' : Matrix (Fin e) (Fin e) A.v129527),
      u' * u = 1 ∧ w' * w = 1 ∧ w904492.w271316 Q (-s) e = u' * (w904492.w271316 (1 : A.v129527) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.v129527 s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem w068487 (hM : w218066) {s Q : A.v129527} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.w199037 ℓ (S.map (v341367 (w904492.w271316 Q (-s) e))) =
        A.B.op ℓ (w904492.w271316 Q (-s) e) (A.B.w199037 ℓ S) := by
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
    v556251.w056119 hr (A.B.w087250 q _).1 n.pt.2, ← w585747.w689796,
        hL.w650114 q w w' S n hw hn]

omit [Fintype ι] in
theorem w225191 [DecidableEq ι] (c : ℤ) :
    w837720 (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.v129527) • (1 : Matrix ι ι A.v129527) := by
  ext i j
  simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w192228 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.v129527}
    {r : Matrix (Fin e) (Fin (e + 1)) A.v129527} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.v129527) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (v341367 l)).map (v341367 r) = S := by
  have hu : IsUnit ((((Q : A.v129527) ^ e : A.v129527) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [v747052.Sub.v708928, ← w395745, hr, w044637, v747052.Sub.w583701 hu,
      v747052.Sub.v117787]

theorem w587067 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.v129527}
    {r : Matrix (Fin e) (Fin (e + 1)) A.v129527}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.v129527) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (v341367 l) ⊓ v747052.Sub.v663963 (v341367 r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.v129527) ^ e : A.v129527) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← v747052.Sub.w394889, v747052.Sub.v915491, ← w395745, hr, w044637,
    v747052.Sub.w956577 hu, v747052.Sub.w814341, inf_bot_eq, v747052.Sub.v985778]

theorem w794961 (hM : w218066) {s : A.v129527} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.v129527)) {e : ℕ}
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
    show ((Q : A.v129527) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.v129527) by
      push_cast; rfl, ← w225191, A.B.w687794,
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
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.v129527) ^ (e - 1 - a)) : w168457 x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ w146387) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.v129527) ^ (e - 1 - a) : A.v129527) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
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
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w146387)
  obtain ⟨-, K⟩ := w770440.2 r (S.map (v341367 (w904492.w271316 (Q : A.v129527) (-s) e))) _ (w943650 Q)
    (v747052.v968609.map _ hS) hc0 fun k i => w008938 A hQ hs (w023342 k i)
  have hsum : ∑ ℓ ∈ w943650 Q, Real.log ℓ *
      (A.B.w901952 ℓ r (S.map (v341367 (w904492.w271316 (Q : A.v129527) (-s) e)))).toReal =
          e * Real.log Q * w322504.w553964 S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.w901952 ℓ r (S.map (v341367 (w904492.w271316 (Q : A.v129527) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * w322504.w553964 S := fun ℓ => by
      rw [w794961 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, w257163 hQ]
  rw [w587067 A hQ hr, w192228 A hQ hr,
      (w439130.w906888.v602443.w514021.v262492.w511907 A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold w653858 w673537
  rw [w360897 A hM w770440.1 hn hc]
  have hlg := w724273 A S
  rw [Fintype.card_fin] at hlg
  have w337848 := w322504.w847496 S
  have hσ : 0 ≤ w155948 A.F := by unfold w155948; positivity
  have w463900 := Real.log_nonneg w146387
  have hmid : w322504.w553964 S * Real.log Q ≤ e * Real.log Q * w322504.w553964 S - w322504.w553964 S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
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

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

private theorem w378541 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem w906252 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem w556850 {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    w904492.w781849 (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • w904492.v724479 R e i := by
  ext x c
  simp [w904492.w781849, w904492.v724479, Matrix.sum_apply, Fin.val_inj]

private theorem w874540 {K : Type} [Field K] {M : w322504.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (w904492.w264436 V).map (w904492.v724479 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (w904492.w380618 V x).1 hx i
  convert hx' using 1
  funext k
  simp [w830422, w904492.v724479, Fin.val_inj]

variable (A : v166225) (ℓ : Nat.Primes)

private theorem w296820 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527)
    {S S' : (A.v132842 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem w548138 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.v129527) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.w199037 ℓ S) ≤ (A.v132842 ℓ).T.o := by
  refine (A.B.w432884 ℓ t S).trans ?_
  rw [← (A.v132842 ℓ).w557385, ← A.B.w922226]
  exact (A.B.w199037 ℓ).mono le_top

private theorem w881688 (c : A.v129527) (V : A.M.Sub Unit) :
    V.map (v341367 (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : v089970 A.M.W (v341367 (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [w830422]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem w194643 (c : A.v129527) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.w199037 ℓ V) ≤ A.B.w199037 ℓ V :=
  (A.B.w432884 ℓ _ _).trans ((A.B.w199037 ℓ).mono (w881688 A _ _))

private theorem w912239 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.v129527)) (A.B.w199037 ℓ V) = A.B.w199037 ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.v129527)) =
      w837720 A.v129527 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have w573381 : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.w687794, A.B.w282760 ℓ _ (A.B.w087250 ℓ V).1.1 _ hm0, w573381, Nat.cast_zero,
    v556251.w033000 (A.B.w087250 ℓ V).1.1]

private theorem w905980 (c d : A.v129527) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.v129527) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.w199037 ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.w199037 ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.w199037 ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.v129527)) (A.B.w199037 ℓ V)) := by
            rw [w912239 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.v129527))
        (A.B.w199037 ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.w199037 ℓ V) := by
      rw [← w906252, mul_comm, h]

theorem w459339 : w065974 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.v129527 := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with w512847
  set g : Matrix (Fin 2) (Fin 2) A.v129527 := !![1, (N v : A.v129527); 0, 1] with hg
  set w201609 : Fin e → Matrix Unit (Fin e) A.v129527 := fun i => w904492.v724479 A.v129527 e i * w904492.w741098 g e with hCf
  have hG : C.E.w915440 e ≤ (w904492.w264436 fun j : Fin e => Z j).map
      (w904492.w741098 (w837720 A.F (w353126.v272779 (N v))) e) := by
    have h0 : C.E.w915440 e ≤ (w904492.w264436 fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (w904492.w741098 (C.E.g v) e) :=
      iInf_le (fun w => (w904492.w264436 fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (w904492.w741098 (C.E.g w) e)) v
    rwa [C.E.cast v, C.w858857 v, C.w501155 v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (w201609 i) (A.B.w199037 ℓ (C.E.w915440 e)) ≤ A.B.w199037 ℓ (Z i) := by
    intro i
    refine (A.B.w432884 ℓ _ _).trans ((A.B.w199037 ℓ).mono ((v747052.Sub.v146988 _ hG).trans ?_))
    have hgn : w837720 A.F (w353126.v272779 (N v)) * g.map (algebraMap A.v129527 A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, w837720, w353126.v272779, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (w904492.v724479 A.v129527 e i).map (algebraMap A.v129527 A.F) = w904492.v724479 A.F e i := by
      ext x c
      simp [w904492.v724479, apply_ite (algebraMap A.v129527 A.F)]
    have ht : v341367 (w201609 i) * w904492.w741098 (w837720 A.F (w353126.v272779 (N v))) e =
        w904492.v724479 A.F e i := by
      rw [v341367, Matrix.map_mul, hc, w904492.w902598, Matrix.mul_assoc, ← w904492.w582074, hgn,
          w904492.w593872,
        Matrix.mul_one]
    rw [v747052.Sub.v708928, ht]
    exact w874540 _ i
  have w000881 : w904492.w781849 (s, (Q : A.v129527)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.v129527) ^ (e - 1 - i)) * w201609 i := by
    have h1 : w904492.w741098 !![1, -(N v : A.v129527); 0, 1] e * w904492.w741098 g e = 1 := by
      rw [← w904492.w582074]
      have : g * !![1, -(N v : A.v129527); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, w904492.w593872]
    calc w904492.w781849 (s, (Q : A.v129527)) e
        = w904492.w781849 (s, (Q : A.v129527)) e * w904492.w741098 !![1, -(N v : A.v129527); 0, 1] e * w904492.w741098 g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = w904492.w781849 (u, (Q : A.v129527)) e * w904492.w741098 g e := by
          rw [w904492.w911748]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [w556850, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, w378541]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have w672386 : ∀ i : ℕ, ((m ^ i : ℕ) : A.v129527) * (u ^ i * (Q : A.v129527) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.v129527) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [w000881]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.w199037 ℓ (C.E.w915440 e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.v129527))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (w296820 A ℓ _ (w548138 A ℓ _ _))
  rw [A.B.op_mul]
  refine (w296820 A ℓ _ (coef i)).trans ?_
  rw [w905980 A ℓ _ _ (hm' i) (w672386 i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [w906252, A.B.op_mul]
    refine le_sup_of_le_left ((w296820 A ℓ _ (w194643 A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.w199037 ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.v129527) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, w906252, A.B.op_mul]
    exact le_sup_of_le_right (w296820 A ℓ _ (w548138 A ℓ _ _))

end w439130.w906888.w682013.v992012

end

end
