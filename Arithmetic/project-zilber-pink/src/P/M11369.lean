module
public import P.M38503

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

variable {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w584322 (u : ℤ) (P N : ℕ) :
    w499676 (w630136 u P 1) 1 N = w996693 ℤ (fun _ : Fin 1 => ()) * w781849 ((u, 1) : ℤ × ℤ) N := by
  ext r i
  have hb : w630136 u P 1 = Polynomial.X - Polynomial.C u := by
    simp [w630136]
  have hr : (r : ℕ) = 0 := by omega
  simp only [w499676, hb]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr, Polynomial.coeff_C_zero, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp [Matrix.mul_apply, w996693, w781849]

theorem w282591 (n : T.Sub Unit) : n.pow (Fin 1) = n.map (w996693 ℤ (fun _ : Fin 1 => ())) := by
  have hEF : w996693 ℤ (fun _ : Fin 1 => ()) * w996693 ℤ (fun _ : Unit => (0 : Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, w996693]
  have hFE : w996693 ℤ (fun _ : Unit => (0 : Fin 1)) * w996693 ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, w996693]
  rw [v747052.Sub.w922803 hEF hFE, v747052.Sub.v795506]
  simp

theorem w835872 {P : ℕ} (hP : 0 < P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o) (G : v897839 M) {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    v918804 b n E G N u 2 ≤ 2 * G.dg := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have w035530 := w697026 b hE hn hon w425667 G u hP 1 k (s := 2) (by norm_num)
  have hC : n ∈ T.C Unit := T.w455080 Unit hn
  have hFE : w996693 ℤ (fun _ : Unit => (0 : Fin 1)) * w996693 ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, w996693]
  have w605702 : lam b n E G (k + 1) u 2 =
      (T.rel ((v036057 b n E (G.S (k + 1))).map (w499676 (w630136 u P 1) 1 (k + 1)))
        (T.w857491 2 (n.pow (Fin 1)))).toReal := by
    rw [w584322, ← v747052.Sub.v708928, w282591, v556251.w956639 2 _ hC,
      w101176 _ _ hFE]
    rfl
  unfold v918804
  rw [w605702]
  push_cast at w035530
  linarith

theorem w811518 (f : ℕ → ℝ) (a J : ℕ) :
    ∑ j ∈ Finset.range (a * J), f j = ∑ m ∈ Finset.range a, ∑ r : Fin J, f (m * J + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun r => f (a * J + r)) J]

theorem w606206 {P : ℕ} (hP : P.Prime) (w552858 : T.v001542 P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o) (G : v897839 M) (v : ℤ) {K N i : ℕ}
    (hi : 1 ≤ i) (w838541 : i ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)),
      (v918804 b n E G N (v + P * j) (2 ^ (i + 1)) - v918804 b n E G N (v + P * j) (2 ^ i)) ≤ 2 ^ K * G.dg := by
  obtain ⟨J, w513829⟩ : ∃ J, J = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hsplit : 2 ^ (K - 1) = 2 ^ (K - i) * J := by
    rw [w513829, ← pow_add]; congr 1; omega
  have w368594 : J ≤ N := w513829 ▸ le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hN
  have w652714 : 2 * J = 2 ^ i := by
    rw [w513829, ← pow_succ']; congr 1; omega
  have hw : (padicValNat P (w120804 P J) : ℝ) ≤ (2 : ℝ) ^ i := by
    have h1 := (w184169 hP J).1
    have h2 : padicValNat P (w120804 P J) ≤ 2 ^ i := w652714 ▸ h1
    exact_mod_cast h2
  rw [hsplit, w811518]
  have w150941 : ∀ m : ℕ, ∑ r : Fin J,
      (v918804 b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ (i + 1)) -
        v918804 b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ i)) ≤ 2 ^ i * G.dg := by
    intro m
    have h := w189976 b hP w552858 hE hn hon w425667 G (v + P * ((m * J : ℕ) : ℤ)) J (N - J) hw
    rw [Nat.sub_add_cancel w368594] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    have w167635 : v + (P : ℤ) * ((m * J + (r : ℕ) : ℕ) : ℤ) = v + P * ((m * J : ℕ) : ℤ) + P * ((r : ℕ) : ℤ) := by
      push_cast; ring
    rw [w167635, pow_succ']
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (K - i)), (2 : ℝ) ^ i * G.dg := Finset.sum_le_sum fun m _ => w150941 m
    _ = 2 ^ K * G.dg := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel w838541]

theorem w099672 {P : ℕ} (hP : P.Prime) (w552858 : T.v001542 P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o) (G : v897839 M) (v : ℤ) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v918804 b n E G N (v + P * j) (2 ^ (K + 1)) ≤
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have key : ∀ m, m ≤ K → ∑ j ∈ Finset.range (2 ^ (K - 1)), v918804 b n E G N (v + P * j) (2 ^ (m + 1)) ≤
      2 ^ (K - 1) * (2 * G.dg) + m * (2 ^ K * G.dg) := by
    intro m
    induction m with
    | zero =>
      intro _
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (K - 1)), 2 * G.dg :=
            Finset.sum_le_sum fun j _ => by
              simpa using w835872 b hP.pos hE hn hon w425667 G hN1 (v + P * j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
    | succ m ih =>
      intro hm
      have hs := w606206 b hP w552858 hE hn hon w425667 G v (i := m + 1) (by omega) hm hN
      have hsum : ∑ j ∈ Finset.range (2 ^ (K - 1)), v918804 b n E G N (v + P * j) (2 ^ (m + 1 + 1)) =
          ∑ j ∈ Finset.range (2 ^ (K - 1)), v918804 b n E G N (v + P * j) (2 ^ (m + 1)) +
          ∑ j ∈ Finset.range (2 ^ (K - 1)),
            (v918804 b n E G N (v + P * j) (2 ^ (m + 1 + 1)) - v918804 b n E G N (v + P * j) (2 ^ (m + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have := ih (by omega)
      push_cast
      linarith
  have hK2 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have := key K le_rfl
  rw [hK2] at this
  linarith

end w883580.Field.w682013
