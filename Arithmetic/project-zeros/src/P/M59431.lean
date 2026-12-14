module

public import P.M49501
public import P.M92805
public import P.M33881

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w411873

open w883580

theorem w064032 : ∃ w175595 : ℕ, ∀ w430135 c : ℕ, (w430135 + 1) * w175595 ≤ c → 20 * (w430135 + 2) ≤ c →
    ∀ (w : w883580.w178017) {B x : ℝ} {sc sc' : w816080} {h : ℝ}, v232698 c B x sc h →
    sc'.ω = sc.ω → sc'.n = sc.n → sc'.T = sc.T → sc'.e = (sc.T ^ (w430135 + 1))⁻¹ → sc'.τ = sc.τ →
    sc'.G = sc.G → sc'.lo = sc.lo → sc'.Y = sc.Y →
    ∀ {β₀ η : ℝ} {n N M : ℕ} (f : Fin N → ℤ → ℕ), 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η → η ≤ 1 / 50 →
    ((w519940 β₀ η : ℤ) : ℝ) ≤ sc.T → (∀ t, w699599 β₀ η n (f t)) → n ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (h * sc.T ^ (w430135 + 1)) ^ w175595 ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α : Fin N × Fin n × Fin M,
      w.w514595 sc' q (w189047.w321324 (w189047.w225257 fun k => f α.1 k - α.2.1) h η)) := by
  obtain ⟨w175595, w513829⟩ := w920300.w417364
  refine ⟨w175595, ?_⟩
  intro w430135 c hc1 _ w B x sc sc' h hs hω hn hT he hτ hG hlo hY β₀ η n N M f w814361 _ w458178 w387727 hK hW hnn
    q _ w094685 w423175
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w236722 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w420040 : (1 : ℝ) ≤ h := w236722.trans hs.w712866
  have w277847 : w175595 ≤ c := le_trans (Nat.le_mul_of_pos_left w175595 (Nat.succ_pos w430135)) hc1
  have hTT' : sc.T ≤ sc.T ^ (w430135 + 1) := le_self_pow₀ w857782 (Nat.succ_ne_zero w430135)
  have w983490 : (sc.T ^ (w430135 + 1)) ^ w175595 ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ w857782 hc1
  have w066497 : 0 < (sc.T ^ (w430135 + 1)) ^ w175595 := pow_pos (pow_pos w404670 _) _
  have w813904 : (h * sc.T ^ (w430135 + 1)) ^ w175595 ≤ (h * sc.T) ^ c := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ w420040 w277847) w983490 w066497.le (pow_nonneg (by linarith) _)
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (w430135 + 1)) ^ w175595)⁻¹ := inv_anti₀ w066497 w983490
  have w961261 : 0 ≤ w519940 β₀ η := by
    unfold w519940
    exact Int.ceil_nonneg (div_pos w814361 w458178).le
  have w000213 : (((w519940 β₀ η).toNat : ℕ) : ℝ) = ((w519940 β₀ η : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg w961261]
  have w491383 : (((w519940 β₀ η).toNat : ℕ) : ℝ) * η ≤ 1 := by
    rw [w000213]
    have h1 : ((w519940 β₀ η : ℤ) : ℝ) < β₀ / η + 1 := by
      unfold w519940
      exact Int.ceil_lt_add_one _
    have h2 : (β₀ / η + 1) * η = β₀ + η := by
      rw [add_mul, div_mul_cancel₀ _ w458178.ne', one_mul]
    have h3 := mul_lt_mul_of_pos_right h1 w458178
    linarith
  let g : w566519 := ⟨h, η, (w519940 β₀ η).toNat, by linarith, w458178, w387727⟩
  have w643445 : w386538 w175595 sc' g (sc.T ^ (w430135 + 1)) := by
    unfold w386538
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (((w519940 β₀ η).toNat : ℕ) : ℝ) ≤ _
      rw [w000213]
      exact hK.trans hTT'
    · show Real.exp ((((w519940 β₀ η).toNat : ℕ) : ℝ) * η) ≤ _
      calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 w491383
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ ≤ sc.T := by linarith [sc.w487912]
        _ ≤ _ := hTT'
    · exact w983490.trans hs.w712866
    · rw [hlo]
      exact w813904.trans hs.w406919
    · rw [hω]
      exact w813904.trans hs.w659948
    · rw [hlo]
      exact hs.w537392
    · rw [hω, hlo]
      intro P hP
      obtain ⟨h1, h2⟩ := hs.thin P hP
      refine ⟨h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · rw [hY, hlo]
      exact hs.w272391
  have hτ' : sc'.τ ≤ ((sc.T ^ (w430135 + 1)) ^ w175595)⁻¹ := by
    rw [hτ]
    have he0 := sc.w126749
    have w579870 : 0 ≤ sc.e / sc.T := div_nonneg he0.le w404670.le
    have w110546 : sc.e / sc.T ≤ sc.e := div_le_self he0.le w857782
    have hi1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w236722
    have he1 := hs.w174030
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ sc.e / sc.T := pow_le_of_le_one w579870 (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have w034648 : ∀ α : Fin N × Fin n × Fin M,
      (w189047.w225257 fun k => f α.1 k - α.2.1).v364617 sc'.n 0 (w519940 β₀ η) := by
    intro α
    obtain ⟨hle, hsupp⟩ := hW α.1
    refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
    · simp only [w189047.w225257]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · simp only [w189047.w225257]
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    · simp only [w189047.w225257]
      have := hle k
      rw [hn] at hj
      exact if_neg (by omega)
    · have hj : j < f α.1 k - α.2.1 := by
        by_contra hc
        exact w713276 (by simp only [w189047.w225257]; exact if_neg hc)
      have hf : f α.1 k ≠ 0 := by omega
      obtain ⟨h0, h1⟩ := hsupp k hf
      refine ⟨h0, ?_⟩
      have h2 : ((k : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ w458178).2 h1
      have h3 : (((k + 1 : ℤ)) : ℝ) ≤ ((w519940 β₀ η : ℤ) : ℝ) := by
        push_cast
        unfold w519940
        exact h2.trans (Int.le_ceil _)
      have h4 : k + 1 ≤ w519940 β₀ η := by exact_mod_cast h3
      omega
  have hk : w519940 β₀ η ≤ (g.K : ℤ) := Int.self_le_toNat _
  have w651868 : sc'.Y ^ sc'.n * (g.β * sc.T ^ (w430135 + 1)) ^ w175595 ≤ q := by
    rw [hY, hn]
    exact w094685
  have w801041 : (q : ℝ) ≤ Real.exp sc'.T := by
    rw [hT]
    exact w423175
  exact w513829 w sc' g (sc.T ^ (w430135 + 1)) (by rw [hT]; exact hTT') (by rw [he]) w643445
    (by rw [hG]; exact w813904.trans hs.w919198) hτ' (by rw [hτ]; exact hs.w669941)
    (fun α : Fin N × Fin n × Fin M => w189047.w225257 fun k => f α.1 k - α.2.1) (w519940 β₀ η) w034648 hk
    q w651868 w801041

end w920300.v493898.w411873
