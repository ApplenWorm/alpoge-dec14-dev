module
public import P.M34784
public import P.M91135
public import P.M23067
public import P.M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

namespace w853526

theorem w896474 {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0) (h : a ^ k ≤ b) :
    a ≤ b ^ ((k : ℝ)⁻¹) := by
  calc a = (a ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hk).symm
    _ ≤ b ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha k) h (by positivity)

end w853526

theorem w707852 : ∀ c' : ℕ, ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ}
    {M : ℕ}, 1 ≤ x → w456370 ce c c' B x w743383 Θ sc h η M →
    w648824.w841544 sc ∧ sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ≤ h * sc.T ∧ h * sc.T ≤ sc.lo ∧ sc.lo ≤ sc.Y ∧
      w502244.w579524 c' w743383 sc h η M ∧ v477383.w142918 (h * sc.T ^ 2) sc.T sc.T⁻¹ ∧
      Θ ^ c' * w648824.v670591 sc 9 ≤ η ∧ Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) ∧ sc.T ^ c' ≤ h := by
  intro c'
  refine ⟨c' + 20, fun ce hce => ⟨1000000 * (c' + 1), ?_⟩⟩
  intro B x w743383 Θ sc h η M _hx s
  have w365863 : c' ≤ 1000000 * (c' + 1) := by omega
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := s.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w796717 : (100 : ℝ) ≤ w743383 := s.w625377
  have w112154 : sc.T ^ (1000000 * (c' + 1)) ≤ h := s.w370779.w712866
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w112154
  have w306346 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have w438916 : sc.T ≤ h * sc.T := by nlinarith
  have w462571 : ∀ m : ℕ, m ≤ 1000000 * (c' + 1) → Θ ^ m ≤ sc.T := fun m hm =>
    (pow_le_pow_right₀ w650868 hm).trans s.step.pow_le
  have w432456 : ∀ k : ℕ, k ≠ 0 → k ≤ 1000000 * (c' + 1) → Θ ≤ sc.T ^ ((k : ℝ)⁻¹) := fun k hk w633647 =>
    w853526.w896474 w423507.le hk (w462571 k w633647)
  have w261925 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact w432456 1000 (by norm_num) (by omega)
  have w458178 : 0 < η := s.w890138
  have w289208 : Θ⁻¹ ≤ η := by
    rw [inv_le_comm₀ w423507 w458178]
    exact s.step.eta
  have w017283 : (10 : ℝ) ^ 5000 ≤ sc.T := by
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ = (100 : ℝ) ^ 2500 := by rw [show (10 : ℝ) ^ 2 = 100 by norm_num]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hΘ 2500
      _ ≤ sc.T := w462571 2500 (by omega)
  have he : ∀ k : ℕ, k ≤ ce → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk => by
    rw [s.w370779.w314360]
    exact inv_anti₀ (pow_pos w404670 k) (pow_le_pow_right₀ w857782 hk)
  have w889606 : w648824.w841544 sc := by
    refine ⟨w017283, ?_, ?_⟩
    · calc (sc.n : ℝ) * Real.log sc.Y ≤ w743383 := s.w370372
        _ ≤ Θ := s.w183412
        _ ≤ _ := w261925
    · rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg w404670.le, Real.rpow_natCast]
      exact he 20 (by omega)
  have w597920 : h * sc.T ≤ sc.lo :=
    (le_self_pow₀ w306346 (by omega : 1000000 * (c' + 1) ≠ 0)).trans s.w370779.w406919
  have w593036 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ w306346 w365863
  have w836543 : (sc.T ^ (1000000 * (c' + 1)))⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos w404670 c') (pow_le_pow_right₀ w857782 w365863)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have w556666 : w502244.w579524 c' w743383 sc h η M :=
    { w350050 := w889606
      w174030 := he c' (by omega)
      w669941 := s.w370779.w669941
      w406919 := w593036.trans s.w370779.w406919
      w659948 := w593036.trans s.w370779.w659948
      w537392 := s.w370779.w537392
      thin := fun P hP => by
        obtain ⟨h1, h2⟩ := s.w370779.thin P hP
        refine ⟨h1, h2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (by linarith [w836543]) (Nat.cast_nonneg _)
      w272391 := s.w370779.w272391
      w919198 := w593036.trans s.w370779.w919198
      w412723 := (pow_le_pow_left₀ (by linarith) s.w183412 c').trans (w462571 c' w365863)
      w935568 := (pow_le_pow_right₀ w857782 w365863).trans w112154
      w219237 := s.step.names.trans w261925
      w890138 := w458178
      w551512 := s.w551512
      w943696 := (Real.log_le_log w404670 w438916).trans s.hT
      w767261 := (le_mul_of_one_le_left (by linarith [sc.w620384]) hn1).trans s.w370372
      w848283 := s.w370372
      w835297 := by
        rw [Real.rpow_neg w404670.le]
        have h2 : Θ ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact w432456 2 (by norm_num) (by omega)
        exact (inv_anti₀ w423507 h2).trans w289208
      w694232 := (pow_le_pow_right₀ (w857782.trans sc.w935568) w365863).trans s.w370779.w445622 }
  have w944431 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have hS1 : sc.T ≤ h * sc.T ^ 2 := w944431.trans (le_mul_of_one_le_left (by positivity) w420040)
  have w240912 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ w857782 (by omega)).trans w112154
  have w106278 : v477383.w142918 (h * sc.T ^ 2) sc.T sc.T⁻¹ :=
    { w414919 := w879478.trans hS1
      w890057 := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans w017283
      w163366 := hS1
      w252365 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right w240912 (by positivity)
      w458423 := (one_div sc.T).le
      w922889 := inv_le_one_of_one_le₀ w857782
      w644784 := ⟨sc.ω, by
        calc (h * sc.T ^ 2) ^ 140 ≤ (h ^ 2 * sc.T ^ 2) ^ 140 :=
              pow_le_pow_left₀ (mul_pos (by linarith) (pow_pos w404670 2)).le
                (mul_le_mul_of_nonneg_right (le_self_pow₀ w420040 (by norm_num)) (by positivity)) 140
          _ = (h * sc.T) ^ 280 := by ring
          _ ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ w306346 (by omega)
          _ ≤ sc.ω.Λ := s.w370779.w659948⟩ }
  have hA : Θ ^ (c' + 1) ≤ sc.T ^ (((19683 : ℕ) : ℝ)⁻¹) :=
    w853526.w896474 (pow_nonneg w423507.le _) (by norm_num)
      (by rw [← pow_mul]; exact w462571 _ (by omega))
  have w686054 : Θ ^ c' * w648824.v670591 sc 9 ≤ η := by
    calc Θ ^ c' * w648824.v670591 sc 9 = Θ ^ c' * (sc.T ^ (((19683 : ℕ) : ℝ)⁻¹))⁻¹ := by
          rw [w648824.v670591, Real.rpow_neg w404670.le, show ((1 / 3 : ℝ) ^ 9) = ((19683 : ℕ) : ℝ)⁻¹ by norm_num]
      _ ≤ Θ ^ c' * (Θ ^ (c' + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos w423507 _) hA) (pow_nonneg w423507.le _)
      _ = Θ⁻¹ := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos w423507 c').ne', one_mul]
      _ ≤ η := w289208
  have w212805 : Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    rw [show (1 / 10 ^ 5 : ℝ) = ((100000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact w853526.w896474 (pow_nonneg w423507.le _) (by norm_num)
      (by rw [← pow_mul]; exact w462571 _ (by omega))
  exact ⟨w889606, he c' (by omega), w438916, w597920, sc.w498222, w556666, w106278, w686054, w212805,
    (pow_le_pow_right₀ w857782 w365863).trans w112154⟩

end w920300.v468098.w167928
