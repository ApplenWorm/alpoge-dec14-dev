module

public import P.M01867

@[expose] public section

namespace w439130.w611278.w960567

open Finset

private lemma w639521 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma w901930 (t : ℕ) : 2 ^ ((t + 2) ^ 2) ≤ ack 26 t := by
  have h1 : (t + 2) ^ 2 ≤ ack 3 t := by
    have := ack_add_one_sq_lt_ack_add_three 0 t
    rw [ack_zero] at this
    simpa [add_assoc] using this
  have h2 : ∀ y, 2 ^ y ≤ ack 3 y := by
    intro y
    have hy : 0 < 2 ^ y := by positivity
    have w376869 : 2 ^ (y + 3) = 8 * 2 ^ y := by rw [pow_add]; ring
    rw [ack_three, w376869]
    omega
  calc 2 ^ ((t + 2) ^ 2) ≤ ack 3 (ack 3 t) := (h2 _).trans (ack_mono_right 3 h1)
    _ ≤ ack (max 3 3 + 2) t := (ack_ack_lt_ack_max_add_two 3 3 t).le
    _ ≤ ack 26 t := ack_mono_left t (by norm_num)

private lemma w564625 {x j t : ℕ} (ht : t ≤ ack 27 (x + j)) :
    ack 26 t ≤ ack 27 (x + (j + 1)) :=
  calc ack 26 t ≤ ack 26 (ack 27 (x + j)) := ack_mono_right 26 ht
    _ = ack 27 (x + (j + 1)) := (ack_succ_succ 26 (x + j)).symm

private lemma w408830 {x j₁ j₂ k a b c : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k)
    (hc : ∀ t, a ≤ t → b ≤ t → c ≤ 2 ^ ((t + 2) ^ 2)) : c ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (hc _ (ha.trans (ack_mono_right 27 (by omega)))
    (hb.trans (ack_mono_right 27 (by omega)))).trans
    ((w901930 _).trans (w564625 le_rfl))

private lemma w300229 {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) :
    a ^ b ≤ 2 ^ ((t + 2) ^ 2) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (w639521 a).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ 2 ^ ((t + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma w205689 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a + b ≤ ack 27 (x + k) :=
  w408830 ha hb h₁ h₂ fun t ha hb =>
    (show a + b ≤ (t + 2) ^ 2 by nlinarith).trans (w639521 _).le

private lemma w554073 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a * b ≤ ack 27 (x + k) :=
  w408830 ha hb h₁ h₂ fun t ha hb =>
    (show a * b ≤ (t + 2) ^ 2 by nlinarith [Nat.mul_le_mul ha hb]).trans
      (w639521 _).le

private lemma w793718 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a ^ b ≤ ack 27 (x + k) :=
  w408830 ha hb h₁ h₂ fun _ ha hb => w300229 ha hb

private lemma w544425 {x j k a : ℕ} (ha : a ≤ ack 27 (x + j)) (h : j < k) :
    a.factorial ≤ ack 27 (x + k) :=
  w408830 ha ha h h fun _ ha _ => (Nat.factorial_le_pow a).trans (w300229 ha ha)

private lemma w434118 {x j k r a u : ℕ} (hr : r ≤ 26) (ha : a ≤ ack r u)
    (hu : u ≤ ack 27 (x + j)) (h : j < k) : a ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ha.trans ((ack_le_ack hr le_rfl).trans
    (w564625 (hu.trans (ack_mono_right 27 (by omega)))))

private lemma w271521 {x a : ℕ} (ha : a ≤ x + 27) : a ≤ ack 27 (x + 0) := by
  have := add_lt_ack 27 x
  rw [add_zero]
  omega

private lemma w644636 {x j a : ℕ} (ha : a ≤ ack 27 (x + j)) (hj : j ≤ 27) :
    a ≤ ack 40 x :=
  calc a ≤ ack 27 (ack 27 x) :=
        ha.trans (ack_mono_right 27 (by have := add_lt_ack 27 x; omega))
    _ ≤ ack (max 27 27 + 2) x := (ack_ack_lt_ack_max_add_two 27 27 x).le
    _ ≤ ack 40 x := ack_mono_left x (by norm_num)

private lemma w039516 (D d : ℕ) :
    |w945773 D d| ≤ ((D * d * (D + D.factorial) : ℕ) : ℝ) := by
  unfold w945773
  have h1 := Real.log_natCast_nonneg D
  have h2 := Real.log_natCast_nonneg D.factorial
  have h3 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D)
  have h4 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D.factorial)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma w376978 {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {g M d' A K : ℕ}
    (hN : N g M ≤ K) (hδ : δ g M ≤ K) (hb : 1 ≤ b g M * A) (hA : A ≤ K) :
    ⌈w573305 N δ b g M d'⌉₊ ≤ d' * (K * K.factorial ^ (4 * g) + K) := by
  apply Nat.ceil_le.mpr
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      simp at hb
      linarith
    · exact h
  have w888057 : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have w671926 : (0 : ℝ) < A := by linarith
  have w055743 : 0 < b g M := by
    by_contra! h
    nlinarith
  have hinv : 1 / (A : ℝ) ≤ b g M := by rw [div_le_iff₀ w671926]; linarith
  have hu1 : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one w671926]; exact w888057
  have hu0 : 0 < 1 / (A : ℝ) := by positivity
  have hsq : 1 / (A : ℝ) ≤ Real.sqrt (b g M) := by
    by_contra! h
    nlinarith [Real.sq_sqrt w055743.le, Real.sqrt_nonneg (b g M)]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ g := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hp : 1 / (A : ℝ) ≤ (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpi)
  have w800614 : -Real.log A ≤ Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) := by
    have := Real.log_le_log hu0 hp
    rwa [one_div, Real.log_inv] at this
  have w826553 : Real.log A ≤ K :=
    (Real.log_le_self w671926.le).trans (by exact_mod_cast hA)
  have w587115 : Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) ≤
      ((K * K.factorial ^ (4 * g) : ℕ) : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
      (Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.factorial_le hδ) _)))
  unfold w573305
  calc (d' : ℝ) * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))
      ≤ d' * (((K * K.factorial ^ (4 * g) : ℕ) : ℝ) + K) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ((d' * (K * K.factorial ^ (4 * g) + K) : ℕ) : ℝ) := by push_cast; ring

theorem w616699 : w920003 := by
  intro r M₁ C₁ L₁ L₂ R N δ b hr w968127 w083373 w564663 w763603 w595790 bN w365524 w128421 g n d
  unfold w945811 at w968127 w083373 w564663 w763603 w595790 bN w365524 w128421
  dsimp only [w283176]
  set x := g + n + d + 5 with hx
  set M := 8 * (M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g))) with hM
  set D := w800876 M g d with hD
  set K := ack 26 (g + M + 5) with hK
  set Q := ack 26 (g + n + M + D * d + 5) with hQ
  have hsum : ∑ d' ∈ range (D * d + 1), (C₁ g n M d' + ⌈w573305 N δ b g M d'⌉₊) ≤
      (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
    calc _ ≤ (range (D * d + 1)).card • (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun d' hd' => ?_
          have w184228 : d' ≤ D * d := Nat.lt_succ_iff.mp (mem_range.mp hd')
          refine Nat.add_le_add ((w083373 g n M d').trans (ack_le_ack hr (by omega))) ?_
          exact (w376978 ((bN g M).trans (ack_le_ack hr le_rfl))
            ((w365524 g M).trans (ack_le_ack hr le_rfl)) (w128421 g M) (ack_le_ack hr le_rfl)).trans
            (Nat.mul_le_mul_right _ w184228)
      _ = _ := by rw [card_range, smul_eq_mul]
  have hε : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have w688553 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |w945773 D d| +
      ∑ d' ∈ range (D * d + 1), ((C₁ g n M d' + ⌈w573305 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
      (((g + 1) * (D * d * (D + D.factorial)) +
        (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
    have h1 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |w945773 D d| ≤
        ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) :=
      mul_le_mul (by linarith) (w039516 D d) (abs_nonneg _) (by positivity)
    have h2 : ∑ d' ∈ range (D * d + 1),
        ((C₁ g n M d' + ⌈w573305 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
        (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    calc _ ≤ ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) +
          (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) :=
          add_le_add h1 h2
      _ = _ := by push_cast; ring
  refine Nat.ceil_le.mpr (w688553.trans (Nat.cast_le.mpr (w644636 (j := 20) ?_ (by norm_num))))
  have hg : g ≤ ack 27 (x + 0) := w271521 (by omega)
  have hn : n ≤ ack 27 (x + 0) := w271521 (by omega)
  have hd : d ≤ ack 27 (x + 0) := w271521 (by omega)
  have h1 : 1 ≤ ack 27 (x + 0) := w271521 (by omega)
  have h2 : 2 ≤ ack 27 (x + 0) := w271521 (by omega)
  have h4 : 4 ≤ ack 27 (x + 0) := w271521 (by omega)
  have h5 : 5 ≤ ack 27 (x + 0) := w271521 (by omega)
  have w376869 : 8 ≤ ack 27 (x + 0) := w271521 (by omega)
  have hM₁ : M₁ g n ≤ ack 27 (x + 1) :=
    w434118 hr (w968127 g n) (w271521 (by omega)) (by norm_num)
  have hL₁ : L₁ g ≤ ack 27 (x + 1) :=
    w434118 hr (w564663 g) (w271521 (by omega)) (by norm_num)
  have hL₂ : L₂ g ≤ ack 27 (x + 1) :=
    w434118 hr (w763603 g) (w271521 (by omega)) (by norm_num)
  have hR : R g ≤ ack 27 (x + 1) :=
    w434118 hr (w595790 g) (w271521 (by omega)) (by norm_num)
  have hP : L₁ g * L₂ g * R g ≤ ack 27 (x + 3) :=
    w554073 (w554073 hL₁ hL₂ (j₁ := 1) (j₂ := 1) (k := 2) (by norm_num) (by norm_num)) hR
      (by norm_num) (by norm_num)
  have w717890 : L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g) ≤ ack 27 (x + 4) :=
    w554073 hP hP (by norm_num) (by norm_num)
  have w140021 : M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g)) ≤ ack 27 (x + 5) :=
    w554073 hM₁ w717890 (by norm_num) (by norm_num)
  have hMb : M ≤ ack 27 (x + 6) := w554073 w376869 w140021 (by norm_num) (by norm_num)
  have hM2 : M ^ 2 ≤ ack 27 (x + 7) := w793718 hMb h2 (by norm_num) (by norm_num)
  have w438011 : 4 * M ^ 2 ≤ ack 27 (x + 8) := w554073 h4 hM2 (by norm_num) (by norm_num)
  have h2g : 2 * g ≤ ack 27 (x + 1) := w554073 h2 hg (by norm_num) (by norm_num)
  have w683248 : (4 * M ^ 2) ^ (2 * g) ≤ ack 27 (x + 9) :=
    w793718 w438011 h2g (by norm_num) (by norm_num)
  have hfac : ((4 * M ^ 2) ^ (2 * g)).factorial ≤ ack 27 (x + 10) :=
    w544425 w683248 (by norm_num)
  have w944241 : d * (4 * M ^ 2) ≤ ack 27 (x + 9) := w554073 hd w438011 (by norm_num) (by norm_num)
  have w728137 : ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) ≤ ack 27 (x + 11) :=
    w554073 hfac w944241 (by norm_num) (by norm_num)
  have w826361 : D ≤ ack 27 (x + 12) := by
    rw [hD, w800876]
    exact w205689 w728137 w438011 (by norm_num) (by norm_num)
  have w296089 : D * d ≤ ack 27 (x + 13) := w554073 w826361 hd (by norm_num) (by norm_num)
  have w998494 : g + M ≤ ack 27 (x + 7) := w205689 hg hMb (by norm_num) (by norm_num)
  have w116160 : g + M + 5 ≤ ack 27 (x + 8) := w205689 w998494 h5 (by norm_num) (by norm_num)
  have w594884 : K ≤ ack 27 (x + 9) := w434118 le_rfl le_rfl w116160 (by norm_num)
  have hKf : K.factorial ≤ ack 27 (x + 10) := w544425 w594884 (by norm_num)
  have w202164 : 4 * g ≤ ack 27 (x + 1) := w554073 h4 hg (by norm_num) (by norm_num)
  have w344882 : K.factorial ^ (4 * g) ≤ ack 27 (x + 11) :=
    w793718 hKf w202164 (by norm_num) (by norm_num)
  have w854993 : K * K.factorial ^ (4 * g) ≤ ack 27 (x + 12) :=
    w554073 w594884 w344882 (by norm_num) (by norm_num)
  have hKK' : K * K.factorial ^ (4 * g) + K ≤ ack 27 (x + 13) :=
    w205689 w854993 w594884 (by norm_num) (by norm_num)
  have w484102 : D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 14) :=
    w554073 w296089 hKK' (by norm_num) (by norm_num)
  have hgn : g + n ≤ ack 27 (x + 1) := w205689 hg hn (by norm_num) (by norm_num)
  have w860765 : g + n + M ≤ ack 27 (x + 7) := w205689 hgn hMb (by norm_num) (by norm_num)
  have w805334 : g + n + M + D * d ≤ ack 27 (x + 14) :=
    w205689 w860765 w296089 (by norm_num) (by norm_num)
  have w333111 : g + n + M + D * d + 5 ≤ ack 27 (x + 15) :=
    w205689 w805334 h5 (by norm_num) (by norm_num)
  have hQb : Q ≤ ack 27 (x + 16) := w434118 le_rfl le_rfl w333111 (by norm_num)
  have w220495 : Q + D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 17) :=
    w205689 hQb w484102 (by norm_num) (by norm_num)
  have w085506 : D * d + 1 ≤ ack 27 (x + 14) := w205689 w296089 h1 (by norm_num) (by norm_num)
  have hS : (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) ≤ ack 27 (x + 18) :=
    w554073 w085506 w220495 (by norm_num) (by norm_num)
  have hDf : D.factorial ≤ ack 27 (x + 13) := w544425 w826361 (by norm_num)
  have w796926 : D + D.factorial ≤ ack 27 (x + 14) := w205689 w826361 hDf (by norm_num) (by norm_num)
  have hdisc : D * d * (D + D.factorial) ≤ ack 27 (x + 15) :=
    w554073 w296089 w796926 (by norm_num) (by norm_num)
  have hg1 : g + 1 ≤ ack 27 (x + 1) := w205689 hg h1 (by norm_num) (by norm_num)
  have w340659 : (g + 1) * (D * d * (D + D.factorial)) ≤ ack 27 (x + 16) :=
    w554073 hg1 hdisc (by norm_num) (by norm_num)
  exact w205689 w340659 hS (by norm_num) (by norm_num)

end w439130.w611278.w960567
