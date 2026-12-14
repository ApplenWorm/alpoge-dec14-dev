import P.M18618

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560

namespace w597945
variable {A : v166225} {n : ℕ} {L : w140411 A n}
structure v502187 (L : w140411 A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.w392597 ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ 4 ≤ L.ρ
  w987722 : 2 * L.N * Real.exp (n * L.S.w794754 - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧ (((K + 2 : ℕ) : ℝ) + 1) * w023137 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + w993491 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  w456622 : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) * (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  w286316 : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤ (2 + K / 2) * (L.ε / 2)
  w464261 : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁

set_option maxHeartbeats 1000000 in
theorem v241572 (h : L.w306008) : v502187 L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, w535036⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, w894435, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, w794754, -, -⟩, sz, -, H1, x⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have w383021 : (1 : ℝ) ≤ L.U := by linarith
  have w857491 : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ w383021 hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ w383021
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have w399601 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [w857491 (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (w399601.trans (pow_le_pow_right₀ w383021 hi))
  have w146188 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have w455129 : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have w585370 : 1 ≤ L.J := (one 36).trans J
  have w510753 : m * L.ρ ≤ L.S.w392597 := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have w308122 : (m : ℝ) * L.ρ ≤ L.S.w392597 := by exact_mod_cast w510753
  have w353073 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [w857491 (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have w588463 : (1 : ℝ) ≤ L.S.w392597 := by exact_mod_cast L.S.one_le
  have c0 := L.S.w727006.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.w392597 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) w308122 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.w392597 → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have w214124 : 0 ≤ L.S.c₀ * (L.S.w392597 : ℝ) ^ 3 := by positivity
  have w553964 : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have w699173 : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have w513829 : L.J ≤ L.h := by
    rw [w140411.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ w383021 (show 3 ≤ 30 by norm_num)]) (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [w140411.top, w140411.h]; field_simp
  have w310890 : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have w936624 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, w140411.ε]; field_simp
  have w663254 : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← w936624, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ w510753, ?_, ?_, by exact_mod_cast w353073⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, w310890⟩, ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [w857491 (show 6 < 7 by norm_num), w857491 (show 7 < 8 by norm_num), w857491 (show 8 < 9 by norm_num), w857491 (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.w794754 - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [w857491 (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) w794754]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [w857491 (show 1 < 4 by norm_num)]
  · rw [← hm, w023137]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12) (mul_nonneg (by linarith) (w553964 (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) w588463)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((w553964 (by linarith)).2.trans (by linarith)) (w553964 (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (w553964 (by linarith)).1 ((w553964 (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [w857491 (show 0 < 12 by norm_num)]) w308122 (by positivity) (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (w857491 (show 18 < 60 by norm_num)) w214124
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, w993491, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) w699173
    have t := term (i := 60) (w553964 one').1 ((w553964 one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ w383021 (show 6 ≤ 60 by norm_num)]) w308122 (by positivity) (by positivity)))
    have hT : L.J ≤ L.top := w513829.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [w857491 (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have w744651 : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.w890138.le
    have a₁ := mul_le_mul_of_nonneg_right w308122 w744651
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [w857491 (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith) (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ w383021 (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) w310890) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.w890138.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨w146188.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ w383021 (show 6 ≤ 30 by norm_num)]
  · intro r e w575353 e0 he r₁ r₂
    rw [eK, w140411.κ₁, ← hε] at *
    have w248409 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) w575353 two_ne_zero).1 (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ w575353 (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.w963999 (by positivity)) (by positivity)
        _ = _ := by rw [w936624]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [w936624]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [w936624]; ring
    have w194885 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le w383021
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [w857491 (show 5 < 25 by norm_num), one 5]) (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) w146188.le).trans_eq (by rw [w936624]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 := fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (w857491 hij) (sq_nonneg ε))
    have w159277 := w (show 6 < 9 by norm_num)
    have w137783 := w (show 7 < 9 by norm_num)
    have w016780 := w (show 8 < 9 by norm_num)
    have w623009 := w (show 9 < 10 by norm_num)
    have w813550 : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (w857491 (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨w146188, lo, by linarith, by linarith, by linarith⟩
end w597945

end w439130.w906888.w682013
