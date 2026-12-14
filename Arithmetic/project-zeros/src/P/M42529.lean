module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M04769
public import P.M93831
public import P.M71805
public import P.M48366

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

structure w362625 (ce c : ℕ) (Θ B x : ℝ) (sc : w816080) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ)
    (P : τ → w189047) (E : τ → ℕ) (U : ℝ) : Prop where
  w370779 : w665743.w864537 ce c B x sc h
  n_eq : sc.n = n
  step : v274379 c Θ sc h η M
  nonempty : Nonempty τ
  card_le : (Fintype.card τ : ℝ) ≤ 2 * Θ
  w265841 : Θ ^ 25 ≤ N
  w880545 : (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  w206267 : (m : ℝ) ≤ n
  w191144 : ∀ α, (P α).v364617 m 0 (w355499 η)
  w435526 : ∀ α, E α ≤ e
  w787621 : ∀ α, sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ E α
  w900685 : e * Real.log 2 ≤ Θ
  w764579 : η ≤ (e * Real.log 2) ^ (-3 : ℝ)
  w146024 : c * Real.log (h * sc.T) ≤ n
  w883062 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U

namespace w965376

theorem w827146 (sc : w816080) : (7 : ℝ) ≤ sc.Y ∧ 1 ≤ Real.log sc.Y := by
  have hY : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra w713276
      rw [Finset.not_nonempty_iff_eq_empty] at w713276
      have h1 := sc.ω.w654244
      rw [w713276, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P₀ hP₀
    exact h7.trans (sc.w694196 P₀ hP₀).2
  refine ⟨hY, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem w418667 {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ j < X := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

theorem w237551 {h η Θ : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (hΘ : 100 ≤ Θ) (w985724 : η⁻¹ ≤ Θ) :
    (w763012.w827927 hh hη w018422 0 (w355499 η)).β = h ∧
      ((w763012.w827927 hh hη w018422 0 (w355499 η)).K : ℝ) ≤ Θ ∧
      Real.exp ((w763012.w827927 hh hη w018422 0 (w355499 η)).K * (w763012.w827927 hh hη w018422 0 (w355499 η)).η)
        ≤ 2 := by
  set g := w763012.w827927 hh hη w018422 0 (w355499 η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have w445158 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have w033601 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have w031357 : (0 : ℤ) ≤ w355499 η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg w445158.le hη.le)
  have w911907 : ((g.K : ℕ) : ℤ) = w355499 η := by
    show (((w355499 η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg w031357, sub_zero]
  have w205450 : (g.K : ℝ) = ((w355499 η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, w911907]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [w205450]
    exact (Int.ceil_lt_add_one _).le
  have w491383 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have w574062 : (g.K : ℝ) ≤ Θ := by
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul w033601 w985724 (inv_nonneg.2 hη.le) (by norm_num)
    linarith
  have w350500 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  refine ⟨hβ, w574062, ?_⟩
  show Real.exp ((g.K : ℝ) * η) ≤ 2
  have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 w491383
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
  have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 w018422
  linarith

theorem w350050 {ce c : ℕ} {Θ B x : ℝ} {sc : w816080} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → w189047} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : w362625 ce c Θ B x sc h η n m τ M N e P E U) : w648824.w841544 sc := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w462571 : Θ ^ c ≤ sc.T := H.step.pow_le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
    rw [h1]
    have h2 : ((10 : ℝ) ^ 2) ^ 2500 ≤ Θ ^ 2500 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
    exact h2.trans ((pow_le_pow_right₀ w650868 hc).trans w462571)
  · have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w462571
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact H.step.w370372.trans h2
  · rw [H.w370779.w314360, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hce)

theorem mid {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : w816080} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → w189047} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (hce : c₀ ≤ ce)
    (hc : 2 * c₀ + 3000 ≤ c) (H : w362625 ce c Θ B x sc h η n m τ M N e P E U) :
    w920300.w698470 c₀ sc (w763012.w827927 hh hη w018422 0 (w355499 η)) (2 * Θ) (e * Real.log 2) := by
  have hcc : c₀ ≤ c := by omega
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by omega)) H.step.pow_le
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans H.w370779.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  obtain ⟨hβ, w574062, w611488⟩ := w237551 hh hη w018422 hΘ H.step.eta
  set g := w763012.w827927 hh hη w018422 0 (w355499 η) with hg
  have w831171 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hcc)
  have w080981 : w111917 c₀ sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, w574062.trans w671688, w611488.trans (by linarith [sc.w487912]), ?_, ?_, ?_, H.w370779.w537392,
      fun Q hQ => ⟨(H.w370779.thin Q hQ).1, (H.w370779.thin Q hQ).2.trans ?_⟩, H.w370779.w272391⟩
    · rw [H.w370779.w314360]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hce)
    · rw [hβ]
      exact H.w370779.w669941
    · rw [hβ]
      exact (pow_le_pow_right₀ w857782 hcc).trans H.w370779.w712866
    · rw [hβ]
      exact (pow_le_pow_right₀ w646872 hcc).trans H.w370779.w406919
    · rw [hβ]
      exact (pow_le_pow_right₀ w646872 hcc).trans H.w370779.w659948
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨w180309, w146394⟩ := w827146 sc
  have w597482 : 0 < sc.Y := by linarith
  have w154330 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : (100 : ℝ) ≤ h * sc.T := by nlinarith [sc.w487912]
    linarith
  obtain ⟨α₀⟩ := H.nonempty
  have hz : 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := H.w787621 α₀
    have h2 : (2 : ℝ) ^ E α₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (H.w435526 α₀)
    have h3 := Real.log_le_log (mul_pos (pow_pos w597482 _) (pow_pos (by linarith) _)) (h1.trans h2)
    rw [Real.log_mul (pow_pos w597482 _).ne' (pow_pos (by linarith) _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3
    linarith
  have w877290 : (100 : ℝ) ≤ c * Real.log (h * sc.T) := by
    have : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by omega)
    nlinarith
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have w981415 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  have w660882 : 2 * Θ ≤ Θ ^ 2 := by nlinarith
  refine ⟨w080981, by nlinarith, H.w900685.trans (by linarith), ?_, by nlinarith, by nlinarith, by linarith, w611488,
    ?_, ?_⟩
  · calc (2 * Θ) ^ c₀ ≤ (Θ ^ 2) ^ c₀ := pow_le_pow_left₀ (by linarith) w660882 c₀
      _ = Θ ^ (2 * c₀) := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ w650868 (by omega)
      _ ≤ sc.T := H.step.pow_le
  · show η ≤ ((e * Real.log 2) ^ 3)⁻¹
    have h1 := H.w764579
    have w333658 : (0 : ℝ) ≤ e * Real.log 2 := by nlinarith
    rwa [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg w333658, Real.rpow_natCast] at h1
  · rw [hβ]
    exact (pow_le_pow_right₀ w646872 hcc).trans H.w370779.w919198

theorem v761929 {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : w816080} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → w189047} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50)
    (hc : 2 * c₀ + 3000 ≤ c) (H : w362625 ce c Θ B x sc h η n m τ M N e P E U) :
    ∃ Ω : τ → ℕ, w920300.Frame c₀ sc (w763012.w827927 hh hη w018422 0 (w355499 η)) (2 * Θ) (e * Real.log 2) N
      (fun α => (P α).w321324 h η) (fun α => 2 ^ E α) Ω := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans H.w370779.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have w347194 : sc.T ≤ h * sc.T := by nlinarith
  obtain ⟨w180309, -⟩ := w827146 sc
  have w722820 : (1 : ℝ) ≤ sc.Y := by linarith
  have hβ : (w763012.w827927 hh hη w018422 0 (w355499 η)).β = h := (w237551 hh hη w018422 hΘ H.step.eta).1
  have hq : ∀ α, sc.Y ^ sc.n * (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ E α := by
    intro α
    have h1 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ w722820 (by omega)
    have h2 : (h * sc.T) ^ c₀ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w646872 (by omega)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (H.w787621 α)
  have w613851 : ∀ α, (h * sc.T) ^ c ≤ (2 : ℝ) ^ E α := fun α =>
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ w722820)).trans (H.w787621 α)
  have htwo : 2 * sc.T ^ c₀ ≤ (h * sc.T) ^ c := by
    have h0 : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc 2 * sc.T ^ c₀ ≤ sc.T * sc.T ^ c₀ := by nlinarith [sc.w487912]
      _ = sc.T ^ (c₀ + 1) := by ring
      _ ≤ (h * sc.T) ^ (c₀ + 1) := pow_le_pow_left₀ (by linarith) w347194 _
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w646872 (by omega)
  obtain ⟨k, w578897, w053627⟩ := w418667 (one_le_pow₀ w857782 : (1 : ℝ) ≤ sc.T ^ c₀)
  have w593438 : ∀ α, k ≤ E α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((w053627.trans htwo).trans (w613851 α))
  have hsplit : ∀ α, ((2 ^ E α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (E α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (w593438 α)]
  refine ⟨fun α => 2 ^ (E α - k), H.card_le, ?_, ?_,
    fun α => (w763012.w489515 (P α) (H.w191144 α) hh hη w018422).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · have w306891 : (2 : ℝ) ^ 20 ≤ Θ ^ 5 :=
      calc (2 : ℝ) ^ 20 = 16 ^ 5 := by norm_num
        _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (2 * Θ) ^ 20 = 2 ^ 20 * Θ ^ 20 := mul_pow _ _ _
      _ ≤ Θ ^ 5 * Θ ^ 20 := mul_le_mul_of_nonneg_right w306891 (by positivity)
      _ = Θ ^ 25 := by ring
      _ ≤ N := H.w265841
  · exact H.w880545.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  · rw [hβ]
    push_cast
    exact hq α
  · push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.w435526 α) (Real.log_nonneg (by norm_num))
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right w578897 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right w053627 (by positivity)

theorem w315591 {ce c : ℕ} {Θ B x : ℝ} {sc : w816080} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → w189047} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : w362625 ce c Θ B x sc h η n m τ M N e P E U) : w142918 ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans H.w370779.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have w347194 : sc.T ≤ h * sc.T := by nlinarith
  have w112154 : sc.T ^ 4 ≤ h := (pow_le_pow_right₀ w857782 (by omega)).trans H.w370779.w712866
  have w102513 : (10 : ℝ) ^ 9 ≤ sc.T :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 9 ≤ 5000)).trans (w350050 hce hc H).1
  refine ⟨?_, w102513, ?_, ?_, le_rfl, (div_le_one (by linarith)).2 w857782, ⟨sc.ω, ?_⟩⟩
  · have : (100 : ℝ) ≤ h * sc.T := by linarith [sc.w487912]
    nlinarith
  · nlinarith
  · calc sc.T ^ 8 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
      _ = (sc.T ^ 4 * sc.T) ^ 2 := by ring
      _ ≤ (h * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right w112154 (by linarith)) 2
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ w646872 (by omega)).trans H.w370779.w659948

end w965376

theorem w821168 : ∀ c₀ : ℕ, ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → w189047)
      (E : τ → ℕ) (U : ℝ) (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50),
    w362625 ce c Θ B x sc h η n m τ M N e P E U →
    w648824.w841544 sc ∧ w920300.w698470 c₀ sc (w763012.w827927 hh hη w018422 0 (w355499 η)) (2 * Θ) (e * Real.log 2) ∧
      (∃ Ω : τ → ℕ, w920300.Frame c₀ sc (w763012.w827927 hh hη w018422 0 (w355499 η)) (2 * Θ) (e * Real.log 2) N
        (fun α => (P α).w321324 h η) (fun α => 2 ^ E α) Ω) ∧
      w142918 ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  intro c₀
  refine ⟨c₀ + 20, fun ce hce => ⟨2 * c₀ + 3000, fun c hc => ?_⟩⟩
  intro Θ B x _ sc h η n m τ _ M N e P E U hh hη w018422 H
  exact ⟨w965376.w350050 (by omega) (by omega) H, w965376.mid hh hη w018422 (by omega) hc H,
    w965376.v761929 hh hη w018422 hc H, w965376.w315591 (by omega) (by omega) H⟩

end w920300.v599355.w046837
