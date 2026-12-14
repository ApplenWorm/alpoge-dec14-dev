module

public import P.M91463
public import P.M69331
public import P.M93831
public import P.M48366
public import P.M24545
public import P.M44996
public import P.M49644
public import P.M47732
public import P.M75229
public import P.M59124

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

set_option maxHeartbeats 800000 in
theorem w803869 : ∀ (c₀ : ℕ) (CA : ℝ), ∃ (w269188 : ℕ) (C : ℝ), 2 ≤ C ∧ CA ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) (k₀ : ℤ) (a b : σ → w189047) (D R o e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ w943200 w801927 em →
    ∀ q' : σ → ℕ, (∀ i, q' i = 2 ^ (5 * sc.n)) →
    ∀ R₀ D₀ w737203 ε : ℝ,
      R₀ = 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T →
      D₀ = N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) → w737203 = Real.sqrt N' * o + 1 / sc.T → ε = e + 2 / sc.T →
    (1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o ∧ R ≤ sc.T ∧ (N' : ℝ) ≤ sc.T ∧
        N' * D ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧ R ^ 2 ≤ N') ∧
      (1 ≤ R₀ ∧ R₀ ≤ sc.T ∧ 0 ≤ D₀ ∧ D₀ ≤ h * sc.T ∧ 0 ≤ w737203 ∧ w737203 ≤ ((2 * Θ) ^ 10)⁻¹ ∧ 0 ≤ ε ∧ ε ≤ 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      D₀ - N' * ∑ i : σ, w942090 sc.n (w076720 h η a (Sum.inr i)) *
          (Real.log (w453241 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      2 * N' * ∑ i : σ, Real.log (w453241 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) ≤ w943200 ∧
      Real.sqrt N' * (e * Real.sqrt (Fintype.card σ)) + Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N', (2 / sc.T) ^ 2) ≤
        ε * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) ∧
      D₀ - N' * ∑ i : σ, w942090 sc.n (w076720 h η a (Sum.inr i)) *
          (Real.log (w453241 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) +
        sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N' * (D - h * (∑ α, w189047.wt (w134067 (a α) (1 / 2)) η m 0 (w355499 η)) * (eq * Real.log 2)) +
          C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N' ∧
      w737203 + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        (C * e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ × Fin N')) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        Real.sqrt (Fintype.card (σ × Fin N')) ∧
      N' * w801927 + 2 * (2 * Θ) ^ 10 ≤ C * N' * (w801927 + Θ ^ C) ∧ N' * em ≤ C * N' * em := by
  intro c₀ CA
  refine ⟨0, max CA 1000, le_trans (by norm_num) (le_max_right _ _), le_max_left _ _, fun ce _ =>
    ⟨max (2 * c₀ + 1) 10000, ?_⟩⟩
  intro c hc Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ w943200 w801927 em hH q' hq' R₀ D₀ w737203 ε
    hR₀ w341762 w868186 hε
  subst hR₀ w341762 w868186 hε
  have hn := hH.n_eq
  subst hn
  haveI : Nonempty σ := hH.nonempty
  have hS := hH.step
  have w654100 : (1000 : ℝ) ≤ max CA 1000 := le_max_right _ _
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hS.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w450995 : 10000 ≤ c := le_trans (le_max_right _ _) hc
  have w009678 : 2 * c₀ + 1 ≤ c := le_trans (le_max_left _ _) hc
  have w774032 : Θ ^ 10000 ≤ sc.T := (pow_le_pow_right₀ w650868 w450995).trans hS.pow_le
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by norm_num)) w774032
  have w134156 : Θ * Θ ^ 2 ≤ sc.T := le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ w650868 (by norm_num)) w774032
  have hN1 : (1 : ℝ) ≤ N' := le_trans (one_le_pow₀ w650868) hH.w265841
  have hP :=
    w393187.w165652 w879478 w285456 w774032 hN1 hH.w880545 hH.w690389 hH.w301840
  clear w774032 w450995
  have w236722 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ w857782 (by omega : 8 ≤ c)).trans hH.w370779.w712866
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) w236722
  have w767044 : (0 : ℝ) < h := by linarith
  have w306346 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w311977 : Real.log (h * sc.T) ≤ Θ := hS.hT
  have w461334 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg w306346
  have w180663 : Real.log sc.T ≤ Θ := (Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le w420040)).trans w311977
  have w662980 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w759327 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w404670]
    linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log ((h * sc.T) ^ 2) = 2 * Real.log (h * sc.T) := by
    rw [Real.log_pow]
    push_cast
    ring
  have w075696 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left sc.w722368.2.1 (Nat.cast_nonneg sc.n)
    linarith [hS.w370372]
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have w578897 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have w532320 : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have w384567 : (Fintype.card σ : ℝ) ≤ Θ := hS.names
  have w595136 : (0 : ℝ) ≤ N' := by linarith
  have hmn : (m : ℝ) ≤ sc.n := hH.w206267
  have w747603 : (eq : ℝ) * Real.log 2 ≤ Θ := hH.w221366
  have he0 := hH.w270443
  have he1 := hH.w174030
  have w116903 := hH.w690389
  have w800707 : 0 ≤ Real.sqrt (N' : ℝ) := Real.sqrt_nonneg _
  have w515400 : 1 ≤ Real.sqrt (N' : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN1
  have w073156 : Real.sqrt (N' : ℝ) ≤ N' := by
    have h1 := Real.sq_sqrt w595136
    have h2 := mul_le_mul_of_nonneg_left w515400 w800707
    linarith
  have w327485 : Θ ≤ Θ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left w423507 w650868
  have w886000 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have w465210 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have w510653 : 0 ≤ 1 / sc.T := by positivity
  have w500739 : ((2 * Θ) ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have w451134 : o ≤ Real.sqrt N' * o := le_mul_of_one_le_left w116903 w515400
  have w122121 : o ≤ 1 := by linarith [hP.2.2.1]
  have w619875 : Real.sqrt ((m + 1) * Fintype.card σ) ≤ 2 * Θ := by
    have h1 := mul_le_mul (by linarith : (m : ℝ) + 1 ≤ Θ + 1) w384567 w532320 (by linarith)
    have h2 : ((m : ℝ) + 1) * Fintype.card σ ≤ (2 * Θ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
  have w842681 : 1 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
    have := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : (1 : ℝ) ≤ m + 1) w578897)
    rwa [Real.sqrt_one] at this
  have w221876 : 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T ≤
      80 * Θ ^ 2 * Real.sqrt N' := by
    have hX : 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 ≤ 8 * Θ := by linarith
    calc 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N' * (8 * Θ) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) w180663 w662980
            (mul_nonneg (by positivity) (by linarith))
      _ = 80 * Θ ^ 2 * Real.sqrt N' := by ring
  have w619423 : (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      3072 * Θ ^ 13 * Real.sqrt N' := by
    have h1 := w009977.w946168 (σ := σ) (N := N') w384567 w650868
    have h2 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) _
    calc (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T
        ≤ (2 * Θ) ^ 11 * (3 / 2 * (Θ * Real.sqrt N')) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) w180663 w662980
            (mul_nonneg h2 (mul_nonneg (by norm_num) (mul_nonneg w423507 w800707)))
      _ = 3072 * Θ ^ 13 * Real.sqrt N' := by ring
  have w923015 : Θ ^ 2 * Real.sqrt N' ≤ Θ ^ 13 * Real.sqrt N' :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w650868 (by norm_num)) w800707
  have w278885 : 2 * (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T) +
      (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      5000 * Θ ^ 13 * Real.sqrt N' := by linarith [mul_nonneg (pow_nonneg w423507 13) w800707]
  have w307765 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have w627222 : (10 : ℝ) ≤ eq := by
    have h1 : sc.T ^ 10 ≤ (2 : ℝ) ^ eq₂ * sc.T ^ 10 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ eq :=
      ((pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ sc.T) 10).trans h1).trans hH.w260017
    have h3 : 10 ≤ eq := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    exact_mod_cast h3
  have w596838 : (6 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul w627222 (le_of_lt Real.log_two_gt_d9) (by norm_num) (Nat.cast_nonneg eq)
    linarith
  have w578721 : 10 / ((eq : ℝ) * Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have w293824 : (sc.n : ℝ) * (eq * Real.log 2) ^ 2 ≤ Θ * Θ ^ 2 :=
    mul_le_mul w075696 (pow_le_pow_left₀ w307765 w747603 2) (sq_nonneg _) w423507
  have w110282 : 2 / sc.T * ((sc.n : ℝ) * (eq * Real.log 2) ^ 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ w404670]
    linarith
  have hA : 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) ≤ 6 * sc.n := by
    have h1 : (2 * (c₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast w009678) w461334).trans hH.w146024
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) w143865
    linarith
  have w671926 : 0 ≤ 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    positivity
  have w799847 : η ≤ 1 / 10 ^ 4 := by
    have := hS.w536597
    norm_num at this ⊢
    exact this
  have hW : ∀ i, 0 ≤ w189047.wt (w134067 (a i) (1 / 2)) η m 0 (w355499 η) ∧
      w189047.wt (w134067 (a i) (1 / 2)) η m 0 (w355499 η) ≤ m := fun i =>
    w920300.v468098.w167928.w574082 hS.w910063 w799847 fun j k => (min_le_left _ _).trans ((hH.w191703 i).2.1 j k)
  have w564347 : m ≤ sc.n := by exact_mod_cast hmn
  have w532384 : ∀ i, w942090 sc.n (w076720 h η a (Sum.inr i)) =
      h * w189047.wt (w134067 (a i) (1 / 2)) η m 0 (w355499 η) := fun i =>
    w920300.v468098.w167928.w196293 w767044 hS.w910063 w564347 (w594127.w206696.w781461 (hH.w191703 i) (1 / 2))
  have hlq : ∀ i, Real.log (w453241 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) : ℝ) = eq * Real.log 2 := fun i => by
    show Real.log ((2 ^ eq : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have w226118 : ∀ i, Real.log (q' i : ℝ) = 5 * sc.n * Real.log 2 := fun i => by
    rw [hq' i, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hper : ∀ i, h * w189047.wt (w134067 (a i) (1 / 2)) η m 0 (w355499 η) * (eq * Real.log 2) - h * (6 * sc.n ^ 2) ≤
      h * w189047.wt (w134067 (a i) (1 / 2)) η m 0 (w355499 η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := fun i => by
    have a2 := mul_le_mul ((hW i).2.trans hmn) hA w671926 w143865
    have a3 := mul_le_mul_of_nonneg_left a2 w767044.le
    linarith
  have w105017 : h * (∑ α, w189047.wt (w134067 (a α) (1 / 2)) η m 0 (w355499 η)) * (eq * Real.log 2) -
      Fintype.card σ * (h * (6 * sc.n ^ 2)) ≤
      ∑ i, h * w189047.wt (w134067 (a i) (1 / 2)) η m 0 (w355499 η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    exact this
  have w314916 := mul_le_mul_of_nonneg_left w105017 w595136
  have w547309 : 0 ≤ N' * (h * (∑ α, w189047.wt (w134067 (a α) (1 / 2)) η m 0 (w355499 η)) * (eq * Real.log 2)) :=
    mul_nonneg w595136 (mul_nonneg (mul_nonneg w767044.le (Finset.sum_nonneg fun i _ => (hW i).1)) w307765)
  obtain ⟨w102513, w856828, w041950, w078457⟩ := w009977.w794287 w879478 w671688 w236722
  have w916436 : sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 5) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left w311977 (pow_nonneg w404670.le 5)
    linarith
  have w058677 : sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 6) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left w311977 (pow_nonneg w404670.le 6)
    linarith
  have w743752 : 0 ≤ Real.log ((h * sc.T) ^ 2) := Real.log_nonneg (one_le_pow₀ w306346)
  have w684349 : (10 ^ 18 : ℝ) ≤ h * sc.T := by
    have := pow_le_pow_left₀ (by norm_num) w879478 9
    norm_num at this
    linarith
  have w456116 : 10 ^ 18 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
    mul_le_mul_of_nonneg_right w684349 (by positivity)
  have w393929 := hH.w934843
  have hD0 := hH.w285291
  have w844260 : (Fintype.card σ : ℝ) * N' ≤ Θ * N' := mul_le_mul_of_nonneg_right w384567 w595136
  have w202417 : (1 : ℝ) ≤ Fintype.card σ * N' := one_le_mul_of_one_le_of_one_le w578897 hN1
  have w810939 := mul_le_mul_of_nonneg_right hP.2.1 w767044.le
  have w549138 : (Fintype.card σ : ℝ) * sc.n ^ 2 ≤ Θ ^ 4 := by
    have h1 := mul_le_mul w384567 (pow_le_pow_left₀ w143865 w075696 2) (sq_nonneg _) w423507
    have h2 : Θ * Θ ^ 2 ≤ Θ ^ 4 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ w650868 (by norm_num)
    linarith
  have w372338 : (N' : ℝ) * (Fintype.card σ * (h * (6 * sc.n ^ 2))) ≤ 6 * (Θ ^ 4 * N' * h) := by
    have := mul_le_mul_of_nonneg_left w549138 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) w595136) w767044.le)
    linarith
  have w665991 : 0 ≤ 2 * ((Fintype.card σ : ℝ) * N') * h := mul_nonneg (by positivity) w767044.le
  have w253792 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤ 21 * (Θ * Θ ^ 2) := by
    have h1 := mul_le_mul he1 w293824 (mul_nonneg w143865 (sq_nonneg _)) (by norm_num)
    have w911673 : (10 ^ 6 : ℝ) ≤ Θ * Θ ^ 2 := by
      have := mul_le_mul w285456 (pow_le_pow_left₀ (by norm_num) w285456 2) (by norm_num) w423507
      norm_num at this
      linarith
    linarith
  have w156563 : 2 * ((Fintype.card σ : ℝ) * N') * h *
      (20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ 42 * (Θ ^ 4 * N' * h) := by
    have a1 := mul_le_mul_of_nonneg_left w253792 w665991
    have a2 : 2 * ((Fintype.card σ : ℝ) * N') * h * (21 * (Θ * Θ ^ 2)) ≤ 2 * (Θ * N') * h * (21 * (Θ * Θ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w844260 (by norm_num)) w767044.le)
        (by positivity)
    linarith
  have w486063 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤
      20 * e * (sc.n * (eq * Real.log 2) ^ 2) + 42 := by linarith
  have w180491 := mul_le_mul_of_nonneg_left w486063 w665991
  have w177971 : sc.T ^ 7 ≤ h := (pow_le_pow_right₀ w857782 (by norm_num)).trans w236722
  have w502803 : sc.T ^ 6 ≤ sc.T ^ 7 := pow_le_pow_right₀ w857782 (by norm_num)
  have w617143 : 0 ≤ h * Fintype.card σ * N' * sc.n ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg w767044.le w532320) w595136) (sq_nonneg _)
  have w020316 : 0 ≤ h * Fintype.card σ * N' * (e * sc.n * (eq * Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg w767044.le w532320) w595136) (mul_nonneg (mul_nonneg he0 w143865) (sq_nonneg _))
  have w209388 : h ≤ h * (Fintype.card σ * N') := le_mul_of_one_le_right w767044.le w202417
  have w858106 : 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) ≤
      max CA 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right w654100 (mul_nonneg (mul_nonneg (mul_nonneg w767044.le w532320) w595136)
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg he0 w143865) (sq_nonneg _))) zero_le_one))
  have w556297 : Θ ^ 16 ≤ Θ ^ (max CA 1000) := by
    have := Real.rpow_le_rpow_of_exponent_le w650868 (le_trans (by norm_num) w654100 : ((16 : ℕ) : ℝ) ≤ max CA 1000)
    rwa [Real.rpow_natCast] at this
  have w988813 : 0 ≤ Θ ^ (max CA 1000) := Real.rpow_nonneg w423507 _
  have w155282 : (10 ^ 4 : ℝ) ≤ Θ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) w285456 2
    norm_num at this
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [hH.w998467]
  · have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ w650868
    have : (N' : ℝ) ≤ 50 * Θ ^ 4 * N' := le_mul_of_one_le_left w595136 (by linarith)
    linarith
  · linarith
  · have h1 := pow_le_pow_left₀ (by linarith [hH.w374580]) hH.w998467 2
    have h2 : Θ ^ 2 ≤ Θ ^ 25 := pow_le_pow_right₀ w650868 (by norm_num)
    linarith [hH.w265841]
  · have h1 : 1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 := by linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left w515400 (by norm_num : (0 : ℝ) ≤ 10)) h1 zero_le_one
      (by positivity)
    have h3 := mul_le_mul h2 w759327 zero_le_one (mul_nonneg (by positivity) (by linarith))
    linarith
  · linarith [hP.1, w221876, w923015, mul_nonneg (pow_nonneg w423507 13) w800707]
  · have := mul_nonneg w595136 hD0
    have := mul_nonneg (pow_nonneg w404670.le 5) w743752
    linarith
  · linarith
  · exact add_nonneg (mul_nonneg w800707 w116903) w510653
  · exact hP.2.2.1
  · have : 0 ≤ 2 / sc.T := by positivity
    linarith
  · have : 2 / sc.T ≤ 1 / 50 := by
      rw [div_le_iff₀ w404670]
      linarith
    linarith
  · linarith [hP.1, w278885]
  · exact w306346
  · simp only [w532384, hlq, w226118]
    rw [w009977.w334988]
    linarith
  · simp only [hlq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hH.w127782]
    have h1 := mul_le_mul w384567 w747603 w307765 w423507
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * N')
    linarith [hP.2.2.2.2.2.2]
  · exact w009977.w551092 w404670 he0
  · simp only [w532384, hlq, w226118]
    rw [w009977.w334988]
    linarith
  · have w674330 : Θ ^ 13 * Real.sqrt N' ≤ Θ ^ 13 * N' := mul_le_mul_of_nonneg_left w073156 (pow_nonneg w423507 13)
    have w399631 : 10 ^ 4 * (Θ ^ 13 * N') ≤ Θ ^ 2 * (Θ ^ 13 * N') :=
      mul_le_mul_of_nonneg_right w155282 (mul_nonneg (pow_nonneg w423507 13) w595136)
    have w514551 : Θ ^ 15 * N' ≤ Θ ^ 16 * N' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w650868 (by norm_num)) w595136
    have w532452 : Θ ^ 16 * N' ≤ Θ ^ (max CA 1000) * N' := mul_le_mul_of_nonneg_right w556297 w595136
    have w760360 : 100 ≤ Θ ^ 15 * N' :=
      le_trans (le_trans w285456 (le_self_pow₀ w650868 (by norm_num))) (le_mul_of_one_le_right (pow_nonneg w423507 _) hN1)
    have w852352 : 1 / sc.T ≤ 1 := by
      rw [div_le_one w404670]
      exact w857782
    linarith
  · have : 1 / sc.T + 2 / sc.T + 2 * (1 / sc.T) = 5 / sc.T := by ring
    linarith [hP.2.2.2.1]
  · have w032394 : w648824.v670591 sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
    rw [w032394]
    have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤
        max CA 1000 * e + sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h1 := mul_le_mul_of_nonneg_left (w886000.trans (by linarith : (3 / 2 : ℝ) ≤ max CA 1000)) he0
      have h2 := mul_le_mul_of_nonneg_left w886000 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.1]
    exact w009977.w143625 w404670 key
  · have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤ 1 := by
      have h1 := mul_le_mul he1 w886000 w465210 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left w886000 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.2.1]
    have := w009977.w143625 (σ := σ) (N := N') w404670 key
    rwa [one_mul] at this
  · have h1 : 2048 * Θ ^ 10 ≤ Θ ^ 16 := by
      have w911673 : (2048 : ℝ) ≤ Θ ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) w285456 6
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_right w911673 (pow_nonneg w423507 10)
      linarith [show Θ ^ 16 = Θ ^ 6 * Θ ^ 10 by ring]
    have h2 : (1 : ℝ) ≤ max CA 1000 * N' := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    have h3 := le_mul_of_one_le_left w988813 h2
    have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg w595136 hH.w273803)
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg w595136 hH.w828084)
    linarith

end w920300.v599355.w046837
