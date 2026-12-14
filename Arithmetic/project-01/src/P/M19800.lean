import P.M90018
import P.M52018

set_option autoImplicit false
noncomputable section
namespace w872523.P
open w810138 w810138.w645496 w647707 Matrix Complex IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w275616.v233583 (w002667 : w914779) {g M R₀ : ℕ} (hR : w299695.w524132 R₀) (hκ : g ≤ R₀) (w596958 : w299695.w988602 g M R₀) (lt : w299695.w130663 g M R₀)
    (ht : w299695.w587303 g M R₀) : ∃ b ≤ w299695.E 2 R₀, ∀ (τ : w300491 g) k, w231743 M k τ →
      ∃ N, w632472 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ w299695.w731930 (99 * r) R₀ ∧ ∀ (τ : w300491 g) k, w231743 M k τ → Module.finrank ℚ (v804134 τ) < r →
      ∃ N, w632472 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, w986238⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := w449691 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, w299695.w546623 hR (by
        rw [w986238]; have := w299695.w765902 (99 * r) R₀; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), fun τ k hk hr => ?_⟩
      clear β
      have e := (w002667 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, w951349, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := w596958 τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((w002667 g τ hk.1).2.2.2.2 𝔫 w951349 nm nn) nm n0 nd
        obtain ⟨N₁, c1, w747348⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (w145824 (by positivity) (w379915 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast w747348).trans
          (w145824 (by positivity) (w379915 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (v460876 g ℚ) + 1)
  replace β := β.trans (w299695.w313451 (w299695.w938564 hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)))
  exact ⟨b, β, fun τ k hk => key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (v804134 τ).toSubmodule))⟩

open w299695 in
theorem w641078 (num : w181703) : w906669 := by
  intro g R k τ s f o
  obtain ⟨w087246, w105579, w358612⟩ := s.2 g le_rfl
  have hM : 0 < w499190 g := Nat.factorial_pos _
  have w113447 := w072069 g _ hM dvd_rfl
  have w219224 : E 80 (E 20 (w499190 g)) ≤ R := by
    rw [w579519]
    exact ((w716650 (lt_ack_right 5 _).le _).trans (ack_le_ack le_rfl (by norm_num))).trans w087246
  clear w087246
  generalize w499190 g = M at hM w113447 w219224
  generalize E 20 M = b at w113447 w219224
  have w774495 := w113447.w641148
  obtain ⟨e1, e2⟩ := w638254 J.w850516 w201251 g M b w113447
  have lv : w527224.v080436 g M := ⟨dvd_trans ⟨4, rfl⟩ w113447.dvd, ⟨_, w113447.w441847, J.w523995 g M hM⟩, w113447.w670872, _, e1⟩
  have h := J.w147913 g M _ lv ⟨w113447.mono (w633640 30 b), e1, (w433116.eqn (w806220 ⟨⟩) w433116.cut g M b w113447 lv).mono (up le_rfl)⟩
  rw [w579519] at h
  obtain ⟨β, hβ, key⟩ := w275616.v233583 (w583025 ⟨⟩) (w774495.E _) (w718892 _ w113447.w131021) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [w579519] at hβ
  replace hβ : β ≤ R := (up hβ).trans w219224
  obtain ⟨C, hC, w748634⟩ := T.w868185 w465531 (w816971 ⟨⟩) (w926195.w203289 w926195.w821773) g M _ _ w113447.base hM b w774495 w113447.le.1 w113447.le.2
  have w421463 : 8 * M ^ 2 * C ≤ R := le_trans (up (v791119 (k := 1) w774495
    (Le.mul (Le.mul Le.v952775 (Le.pow (Le.v570375 (w718892 1 w113447.le.1)) Le.v952775)) (Le.v570375 hC)))) w219224
  clear w219224 h e1 e2 hC
  have pr := w143326 hM
  have w174531 : IsIntegral ℚ _ := (pr.isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional w174531
  have w833574 : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ 8 * M ^ 2 := by
    rw [adjoin.finrank w174531, ← Polynomial.cyclotomic_eq_minpoly_rat pr (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain ⟨k₁, a, d₁⟩ := w748634 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance
    (le_sup_left (b := k) (mem_adjoin_simple_self _ _)) fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := o.2 σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  have d₂ : Module.finrank ℚ k₁ ≤ w857491 1 R (Module.finrank ℚ k) := by
    refine le_trans ?_ ((num.2.1 0 R _ s.1).2.2 R le_rfl).1
    rw [Finset.card_singleton, mul_one] at d₁
    refine (d₁.trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ w833574)))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (w421463.trans ((Nat.le_mul_self R).trans (Nat.lt_pow_self (by norm_num)).le))
  obtain ⟨N, cN, hN⟩ := key τ k₁ a
  replace hN : N ≤ w857491 2 R (Module.finrank ℚ k) := (hN.trans (Nat.pow_le_pow_right (by omega) hβ)).trans
    (num.1 0 1 2 R _ _ s.1 (by omega) (by omega) d₂)
  obtain ⟨γ, hγ⟩ := w113447.red.1 τ o.1
  have w293067 := w113447.red.2.1 _ hγ
  obtain ⟨𝔥, a1, a2⟩ := (w587612 ⟨⟩ g γ τ).1 N cN
  have w460362 : (0 : ℝ) < w810138.N.v040221 g := by exact_mod_cast w810138.N.w546157 g
  obtain ⟨κ, hκ, w393090⟩ := w023656 w085930 w927982 g _ (one_div_pos.2 w460362) R s.1 (by omega)
    (by rw [one_div, inv_inv]; exact_mod_cast w105579)
  have l : (N + 2) ^ κ ≤ w857491 16 R (Module.finrank ℚ k) := (Nat.pow_le_pow_right (by omega) hκ).trans
    (num.1 13 2 16 R _ _ s.1 (by omega) (by omega) hN)
  refine ⟨γ, 𝔥, w293067, a1, fun x m => Submodule.span_mono ?_
    ((w393090 𝔥 _ ((w764068 g _).2.1 𝔥 a1.1).1).1 N w293067 a2 m)⟩
  rintro y ⟨w223984, z, y2, w501625⟩
  exact ⟨w223984, z, y2, fun i j => (w501625 i j).trans (by exact_mod_cast l)⟩

end w872523.P
