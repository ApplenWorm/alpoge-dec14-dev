module

public import P.M29847
public import P.M09364
public import P.M78089

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w831772

namespace w935668

theorem w089090 (w669257 j o : ℕ) (hj : j < 2 * w669257) (ho : o < 2 * w669257) (u : ℤ) (hu : u ≠ 0) :
    |(((-1 : ℚ) ^ o * (((2 * w669257 - j + o - 1).choose o : ℕ) : ℚ) *
        (u : ℚ) ^ (-((2 * w669257 - j + o : ℕ) : ℤ)) : ℚ) : ℝ)| ≤ 4 ^ (2 * w669257) := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hz : |(u : ℝ)| ^ (-((2 * w669257 - j + o : ℕ) : ℤ)) ≤ 1 := by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hc : (((2 * w669257 - j + o - 1).choose o : ℕ) : ℝ) ≤ 4 ^ (2 * w669257) := by
    have h : (2 * w669257 - j + o - 1).choose o ≤ 4 ^ (2 * w669257) :=
      calc (2 * w669257 - j + o - 1).choose o ≤ 2 ^ (2 * w669257 - j + o - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (2 * w669257)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (2 * w669257) := by rw [pow_mul]; norm_num
    exact_mod_cast h
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
    Rat.cast_intCast]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_zpow]
  calc (((2 * w669257 - j + o - 1).choose o : ℕ) : ℝ) * |(u : ℝ)| ^ (-((2 * w669257 - j + o : ℕ) : ℤ))
      ≤ (((2 * w669257 - j + o - 1).choose o : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
    _ ≤ 4 ^ (2 * w669257) := by rw [mul_one]; exact hc

theorem w523271 (N : ℕ) (hN : 1 ≤ N) : ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 4 * Real.log (2 * N) := by
  have w667311 := Real.log_two_gt_d9
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w160814 : 0 ≤ Real.log N := Real.log_nonneg hN'
  rw [Real.log_mul (by norm_num) (by positivity)]
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    simp
    linarith
  · have hc := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
    rw [Nat.pred_eq_sub_one] at hc
    have w463900 : (((Nat.clog 2 N - 1 : ℕ) : ℝ)) * Real.log 2 < Real.log N := by
      have h2 : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < N := by exact_mod_cast hc
      have h3 := Real.log_lt_log (by positivity) h2
      rwa [Real.log_pow] at h3
    have hcle : ((Nat.clog 2 N : ℕ) : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 N ≤ (Nat.clog 2 N - 1) + 1 := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt w667311) hp]

theorem w549371 (N : ℕ) (hN : 1 ≤ N) : w894435 (N + N) ≤ 4 * N * Real.log (2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold w894435
  push_cast
  have h2 : Real.log (2 * ((N : ℝ) + N)) = Real.log 2 + Real.log (2 * N) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h3 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ N)]

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w049555 (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.w669257)) × Unit) (Fin (2 * F.w669257) × Fin k) ℚ :=
  Matrix.of fun p w957165 => F.v388986 a c p.1 w957165

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem w182883 (a : ℕ) (c : Fin k) (n : ℕ) (x : Fin (2 * F.w669257) × Fin k → W)
    (m : Fin (k * (2 * F.w669257))) :
    v089970 W (F.w338451 a c n) x m = if (m : ℕ) < n then v089970 W (F.v388986 a c) x m else 0 := by
  rw [w830422]
  split_ifs with h
  · rw [w830422]; simp [w338451, h]
  · simp [w338451, h]

theorem w222653 (a : ℕ) (c : Fin k) (x : Fin (2 * F.w669257) × Fin k → W)
    (p : Fin (k * (2 * F.w669257)) × Unit) : v089970 W (w049555 F a c) x p = v089970 W (F.v388986 a c) x p.1 := by
  simp [w830422, w049555]

theorem w690759 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.w669257))) (x : Fin (2 * F.w669257) × Fin k → W)
    (u : Unit) : v089970 W (F.w320826 a c n) x u = v089970 W (F.v388986 a c) x n := by
  simp [w830422, w320826]

theorem w137183 {m : ℕ} (n : ℕ) (y : Fin m × Unit → W) (p : Fin m × Unit) :
    v089970 W (Matrix.of fun p q : Fin m × Unit => if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) y p =
      if (p.1 : ℕ) < n then y p else 0 := by
  rw [w830422]
  split_ifs with h <;> simp [h]

theorem w934970 (a : ℕ) (c : Fin k) (n : ℕ) :
    v747052.Sub.v663963 (F.w338451 a c n) (⊥ : A.M.Sub (Fin (k * (2 * F.w669257)))) =
      v747052.Sub.v663963 (w049555 F a c) (v747052.Sub.v663963 (Matrix.of fun p q : Fin (k * (2 * F.w669257)) × Unit =>
        if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) ⊥) := by
  ext x
  simp only [v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot, funext_iff, Pi.zero_apply,
    w182883, w137183, w222653]
  constructor
  · intro h p
    exact h p.1
  · intro h m
    exact h (m, ())

theorem w016717 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.w669257))) :
    v747052.Sub.v663963 (F.w338451 a c ((n : ℕ) + 1)) (⊥ : A.M.Sub (Fin (k * (2 * F.w669257)))) =
      v747052.Sub.v663963 (F.w338451 a c n) ⊥ ⊓ v747052.Sub.v663963 (F.w320826 a c n) (⊥ : A.M.Sub Unit) := by
  ext x
  simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot,
    funext_iff, Pi.zero_apply, w182883, w690759, forall_const]
  constructor
  · intro h
    refine ⟨fun m => ?_, ?_⟩
    · have hm := h m
      by_cases h1 : (m : ℕ) < n
      · rw [if_pos (by omega)] at hm
        rw [if_pos h1]
        exact hm
      · rw [if_neg h1]
    · have hm := h n
      rwa [if_pos (by omega)] at hm
  · rintro ⟨h, hn⟩ m
    by_cases h1 : (m : ℕ) < n + 1
    · rw [if_pos h1]
      by_cases h2 : (m : ℕ) < n
      · have hm := h m
        rwa [if_pos h2] at hm
      · have hmn : m = n := Fin.ext (by omega)
        rw [hmn]
        exact hn
    · rw [if_neg h1]

theorem w072899 (a : ℕ) (c : Fin k) : F.w338451 a c 0 = 0 := by
  ext m w957165
  simp [w338451]

theorem w805939 (a : ℕ) (c : Fin k) : F.w116281 a c 0 = F.S := by
  simp [w116281, w072899, v747052.Sub.v306500]

theorem w829966 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.w669257))) :
    F.w116281 a c ((n : ℕ) + 1) = F.w116281 a c n ⊓ v747052.Sub.v663963 (F.w320826 a c n) (⊥ : A.M.Sub Unit) := by
  simp only [w116281]
  rw [w016717, inf_assoc]

theorem w348285 (a : ℕ) (c : Fin k) (n : ℕ) :
    (F.w116281 a c n).map (w049555 F a c) = w207480 (F.S.map (w049555 F a c)) n := by
  unfold w207480
  simp only [w116281]
  rw [w934970, v747052.Sub.w394889]

theorem w485507 (a : ℕ) (c : Fin k) :
    ((F.w116281 a c (k * (2 * F.w669257))).map (w049555 F a c) : A.M.Sub (Fin (k * (2 * F.w669257)) × Unit)) = ⊥ := by
  rw [w348285]
  unfold w207480
  have h : v747052.Sub.v663963 (Matrix.of fun p q : Fin (k * (2 * F.w669257)) × Unit =>
      if p = q ∧ (p.1 : ℕ) < k * (2 * F.w669257) then (1 : ℚ) else 0)
        (⊥ : A.M.Sub (Fin (k * (2 * F.w669257)) × Unit)) = ⊥ := by
    ext y
    simp only [v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot, funext_iff, Pi.zero_apply, w137183]
    simp
  rw [h, inf_bot_eq]

theorem w544581 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.w669257))) :
    w715969 (κ := Unit) n * w049555 F a c = F.w320826 a c n := by
  ext u w957165
  simp [w715969, w049555, w320826, Matrix.mul_apply]

theorem w339479 (a : ℕ) (c : Fin k) (h : w027489 (F.v388986 a c) (4 ^ (2 * F.w669257))) :
    w027489 (w049555 F a c) (4 ^ (2 * F.w669257)) := fun p w957165 => by
  simpa [w049555] using h p.1 w957165

theorem w516387 : A.v968609 F.S := by
  unfold S w022620
  exact w929122 fun v => w739496 fun i => (F.E.fin v).2 _

end w935668

theorem w761329 {A : v746865} {k : ℕ} (F : w831772 A k) {a : ℕ} (ha : 1 ≤ a)
    (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) : w027489 (F.v388986 a c) (4 ^ (2 * F.w669257)) := by
  intro n w957165
  have hn : (n : ℕ) / k < 2 * F.w669257 :=
    (Nat.div_lt_iff_lt_mul (by have := F.two_le; omega)).2 (lt_of_lt_of_eq n.2 (Nat.mul_comm _ _))
  have h := w935668.w089090 F.w669257 w957165.1 ((n : ℕ) / k) w957165.1.2 hn _ (hu (F.v111767 c n) w957165.2)
  exact h

theorem w254714 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (F : w831772 A k) (a : ℕ),
    1 ≤ a → (∀ w v, F.u a w v ≠ 0) → ∀ c : Fin k,
      d.deg F.S - ∑ n : Fin (k * (2 * F.w669257)), d.deg ((F.w116281 a c n).map (F.w320826 a c n) : A.M.Sub Unit) +
          ∑ n : Fin (k * (2 * F.w669257)), tor d (F.w116281 a c n) (F.w320826 a c n) ≤
        k * (2 * F.w669257 : ℕ) ^ 2 * Real.log 4 +
          C * (k * (2 * F.w669257) : ℕ) * Real.log (2 * (k * (2 * F.w669257) : ℕ)) := by
  obtain ⟨C0, w819175⟩ := w662346
  refine ⟨8 + 4 * max C0 0, ?_⟩
  intro A d k F a ha hu c
  have hS := w935668.w516387 F
  have hSn : ∀ n : ℕ, A.v968609 (F.w116281 a c n) := fun n => w067405 hS (w258868 _ w870049)
  have hper : ∀ n : Fin (k * (2 * F.w669257)), tor d (F.w116281 a c n) (F.w320826 a c n) =
      (d.w921249 (F.w116281 a c n) (w935668.w049555 F a c) -
          d.w921249 (F.w116281 a c ((n : ℕ) + 1)) (w935668.w049555 F a c)) +
        d.w921249 (w207480 (F.S.map (w935668.w049555 F a c)) n) (w715969 (κ := Unit) n) +
        (d.deg (F.w116281 a c ((n : ℕ) + 1)) - d.deg (F.w116281 a c n)) +
        d.deg ((F.w116281 a c n).map (F.w320826 a c n) : A.M.Sub Unit) := by
    intro n
    have hmul := d.w912273 (hSn n) (w715969 (κ := Unit) n) (w935668.w049555 F a c)
    rw [w935668.w544581, ← w935668.w829966, w935668.w348285] at hmul
    simp only [tor]
    rw [← w935668.w829966]
    linarith
  rw [Finset.sum_congr rfl fun n _ => hper n]
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ n : Fin (k * (2 * F.w669257)), (d.w921249 (F.w116281 a c n) (w935668.w049555 F a c) -
      d.w921249 (F.w116281 a c ((n : ℕ) + 1)) (w935668.w049555 F a c)) =
      d.w921249 (F.w116281 a c 0) (w935668.w049555 F a c) -
        d.w921249 (F.w116281 a c (k * (2 * F.w669257))) (w935668.w049555 F a c) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.w921249 (F.w116281 a c m) (w935668.w049555 F a c) -
      d.w921249 (F.w116281 a c (m + 1)) (w935668.w049555 F a c)) _).trans
      (Finset.sum_range_sub' (fun m => d.w921249 (F.w116281 a c m) (w935668.w049555 F a c)) _)
  have e2 : ∑ n : Fin (k * (2 * F.w669257)), (d.deg (F.w116281 a c ((n : ℕ) + 1)) - d.deg (F.w116281 a c n)) =
      d.deg (F.w116281 a c (k * (2 * F.w669257))) - d.deg (F.w116281 a c 0) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.deg (F.w116281 a c (m + 1)) - d.deg (F.w116281 a c m)) _).trans
      (Finset.sum_range_sub (fun m => d.deg (F.w116281 a c m)) _)
  have w694113 : ∑ n : Fin (k * (2 * F.w669257)), d.w921249 (w207480 (F.S.map (w935668.w049555 F a c)) n)
      (w715969 (κ := Unit) n) = w569136 d (F.S.map (w935668.w049555 F a c)) := rfl
  rw [e1, e2, w694113, w935668.w805939]
  have h0 : d.w921249 (F.w116281 a c (k * (2 * F.w669257))) (w935668.w049555 F a c) = 0 :=
    d.w384732 (hSn _) (w935668.w485507 F a c)
  have hlast : d.deg (F.w116281 a c (k * (2 * F.w669257))) ≤ 0 := d.nonpos _ (hSn _)
  have hnorm := w935668.w339479 F a c (w761329 F ha hu c)
  have hV := d.w843038 hS (by positivity : (0 : ℝ) < 4 ^ (2 * F.w669257)) hnorm
  have hcard : Fintype.card (Fin (2 * F.w669257) × Fin k) + Fintype.card (Fin (k * (2 * F.w669257)) × Unit) =
      k * (2 * F.w669257) + k * (2 * F.w669257) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    ring
  rw [hcard] at hV
  have hlg : w322504.w553964 (M := A.M) (F.S.map (w935668.w049555 F a c) :
      A.M.Sub (Fin (k * (2 * F.w669257)) × Unit)) ≤ ((k * (2 * F.w669257) : ℕ) : ℝ) := by
    calc w322504.w553964 (M := A.M) (F.S.map (w935668.w049555 F a c) : A.M.Sub (Fin (k * (2 * F.w669257)) × Unit))
        ≤ w322504.w553964 (M := A.M) (⊤ : A.M.Sub (Fin (k * (2 * F.w669257)) × Unit)) :=
          w322504.w367611.monotone le_top
      _ = ((k * (2 * F.w669257) : ℕ) : ℝ) := by
          rw [w322504.w038050, A.mass]
          simp
  have w455866 : 0 ≤ Real.log ((4 : ℝ) ^ (2 * F.w669257)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hV' : d.w921249 F.S (w935668.w049555 F a c) ≤
      k * (2 * F.w669257 : ℕ) ^ 2 * Real.log 4 + 2 * w894435 (k * (2 * F.w669257) + k * (2 * F.w669257)) := by
    have h1 := mul_le_mul_of_nonneg_right hlg w455866
    have h2 : ((k * (2 * F.w669257) : ℕ) : ℝ) * Real.log ((4 : ℝ) ^ (2 * F.w669257)) =
        k * (2 * F.w669257 : ℕ) ^ 2 * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hΦ := w819175 A d Unit (k * (2 * F.w669257)) (F.S.map (w935668.w049555 F a c)) (w807091 _ hS)
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hΦ
  have hN1 : 1 ≤ k * (2 * F.w669257) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.w992836; omega)
  have w271105 : (0 : ℝ) ≤ ((k * (2 * F.w669257) : ℕ) : ℝ) := Nat.cast_nonneg _
  have w005232 := w935668.w523271 (k * (2 * F.w669257)) hN1
  have w575453 := w935668.w549371 (k * (2 * F.w669257)) hN1
  have w375447 : (0 : ℝ) ≤ ((Nat.clog 2 (k * (2 * F.w669257)) : ℕ) : ℝ) + 1 := by positivity
  have w763155 : w569136 d (F.S.map (w935668.w049555 F a c)) ≤
      max C0 0 * ((k * (2 * F.w669257) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.w669257) : ℕ) : ℝ))) := by
    calc w569136 d (F.S.map (w935668.w049555 F a c))
        ≤ C0 * ((k * (2 * F.w669257) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.w669257)) : ℕ) : ℝ) + 1) := hΦ
      _ ≤ max C0 0 * ((k * (2 * F.w669257) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.w669257)) : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) w271105) w375447
      _ ≤ _ := mul_le_mul_of_nonneg_left w005232 (mul_nonneg (le_max_right _ _) w271105)
  have hfin : (8 + 4 * max C0 0) * ((k * (2 * F.w669257) : ℕ) : ℝ) *
      Real.log (2 * ((k * (2 * F.w669257) : ℕ) : ℝ)) =
      2 * (4 * ((k * (2 * F.w669257) : ℕ) : ℝ) * Real.log (2 * ((k * (2 * F.w669257) : ℕ) : ℝ))) +
        max C0 0 * ((k * (2 * F.w669257) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.w669257) : ℕ) : ℝ))) := by
    ring
  rw [hfin]
  linarith

end w831772

end w920300.w403676
