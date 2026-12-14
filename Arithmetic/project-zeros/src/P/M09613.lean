module
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M17051

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w248216

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter

open Classical

private theorem w983463 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : w211475 η m g) (a : σ₀) :
    (w189047.w225257 (g a)).v364617 m 0 (w355499 η) := by
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w189047.w225257]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [w189047.w225257]
    split_ifs <;> simp
  · have h1 : ¬ j < g a k := not_lt.2 (le_trans (hg.1 a k) hj)
    simp [w189047.w225257, h1]
  · have hj : j < g a k := by
      by_contra h1
      exact w713276 (by simp [w189047.w225257, h1])
    obtain ⟨w652902, w699129⟩ := hg.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hneg : (k : ℝ) * η < 0 := by nlinarith
      have := Real.exp_lt_exp.2 hneg
      rw [Real.exp_zero] at this
      linarith
    · have hle : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact w699129
      have hlt : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hk : (k : ℝ) < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        nlinarith
      exact Int.lt_ceil.2 hk

theorem w902145 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) (U : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → Real.log q ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → w648824.w841544 sc →
    ∀ Q₀ : ℕ, (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∃ (Q₁ : ℕ) (_ : NeZero Q₁), (q : ℝ) * sc.T ^ 10 ≤ Q₁ ∧ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ ∧
      3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ ∧ Real.log Q₁ ≤ U ∧
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (∀ a : σ₀, w.w514595 sc Q₁ ((w189047.w225257 (g a)).w321324 h η)) := by
  obtain ⟨w269188, hce⟩ := w594127.w016387.w825736 hH
  refine ⟨w269188, fun ce w172688 => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce w172688
  refine ⟨4, fun C hC => ⟨max c₁ 2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' U w978939 w878374 hr1 hrm hmn w531083 hq hq' w721042 w315701 w889606 Q₀ w686030 w655398 w977650
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have w009678 : 2000 ≤ c := le_trans (le_max_right _ _) hc
  have w250188 : (2000 : ℝ) ≤ c := by exact_mod_cast w009678
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w735590 : 0 < sc.T := by linarith
  have w831488 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w735590]
    have := Real.exp_one_lt_d9
    linarith [sc.w487912]
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) w978939.w712866
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w722820 : 1 ≤ sc.Y := by
    have w713276 : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := sc.ω.w654244
      rw [hS, Finset.sum_empty] at h1
      norm_num at h1
    obtain ⟨P, hP⟩ := w713276
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
    have w768970 := (sc.w694196 P hP).2
    have : ((P : ℕ) : ℝ) ≤ sc.Y := w768970
    linarith
  have w693152 : (1 : ℝ) ≤ q' :=
    le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ w722820) (one_le_pow₀ w306346)) hq'
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w630082 : (1 : ℝ) ≤ Q₀ := le_trans (one_le_mul_of_one_le_of_one_le w693152 w957931) w686030
  have w359129 : (0 : ℝ) < Q₀ := by linarith
  have w938919 : 10 * Real.log sc.T ≤ Real.log Q₀ := by
    have h1 := Real.log_le_log (by positivity) w686030
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_nonneg w693152
    push_cast at h1
    linarith
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast w878374.w917391
  have w177481 : 4 * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right hC w143865
  have w916902 : 2000 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right w250188 (by linarith)
  have w844436 : 2005 * Real.log sc.T ≤ U := by linarith
  have hΘ : Θ ≤ U / 10 := by
    have w650868 : (1 : ℝ) ≤ Θ := by linarith [w878374.ge]
    have w846707 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
      norm_num
    have w462571 : (Θ ^ 2) ^ (1000 : ℕ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [htT, ← pow_mul]
      exact le_trans (pow_le_pow_right₀ w650868 w009678) w878374.pow_le
    have hsq : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num) w846707 w462571
    have w715732 : 100 * Θ ≤ Θ ^ 2 := by nlinarith [w878374.ge]
    linarith
  have w203289 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])) w957931
  have w959584 : (Q₀ : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have e : (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = (Q₀ : ℝ) * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := by ring
    rw [e]
    exact le_mul_of_one_le_right w359129.le w203289
  have hb1 : (1 : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := le_trans w630082 w959584
  have hM1 : (1 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := le_trans hb1 (le_max_right _ _)
  have w406952 : max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := Nat.le_ceil _
  have hcM : (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ 2 * max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
    linarith
  have hcpos : (0 : ℝ) < (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by linarith
  have w657298 : Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) + Real.log 2 ≤ U := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hr1 : Real.log ((r : ℝ) + 1) ≤ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1)
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have w444890 : (r : ℝ) * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left h3 hr0
    push_cast
    linarith
  have w064753 : 0 < q → Real.log ((q : ℝ) * sc.T ^ 10) + Real.log 2 ≤ U := by
    intro w190203
    have w363424 : (0 : ℝ) < q := by exact_mod_cast w190203
    rw [Real.log_mul w363424.ne' (by positivity), Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast
    linarith
  have w260099 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ U := by
    have h1 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ Real.log 2 + Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hcpos hcM
    rcases le_total ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) with hab | hab
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by rw [max_eq_right hab]
      linarith
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((q : ℝ) * sc.T ^ 10) := by rw [max_eq_left hab]
      have w190203 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hab
          simp at hab
          linarith
        · exact h0
      linarith [w064753 w190203]
  have w078687 : (Q₀ : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := le_trans w959584 (le_trans (le_max_right _ _) w406952)
  have w342187 : Real.log Q₀ ≤ U := by linarith
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  haveI w713276 : NeZero ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ := ⟨by
    intro h0
    rw [h0] at hcpos
    simp at hcpos⟩
  have w625366 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ (q' : ℝ) := by
    refine le_trans ?_ hq'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w722820 (by omega)) (by positivity)
  have w132842 : (q' : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) w957931
    linarith
  have w365556 := hc₁ c hc1 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' w978939 w878374 hmn w625366
  refine ⟨⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊, w713276, le_trans (le_max_left _ _) w406952, le_trans (le_max_right _ _) w406952,
    le_trans w655398 (Real.log_le_log w359129 w078687), w260099, by linarith,
    ⟨fun a => Classical.choice ((w365556 (w189047.w225257 (g a)) (w983463 w878374.w910063 w531083 a)).2
      ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ w132842 (by linarith))⟩⟩

end w920300.v599355.w248216
