module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M16091
public import P.M32319
public import P.M07908
public import P.M72443
public import P.M09968
public import P.M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127.w016387

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w825736 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (M m q₃ : ℕ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η M → (m : ℝ) ≤ sc.n →
    sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    ∀ P : w189047, P.v364617 m 0 (w355499 η) →
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ Θ →
        ∃ ζ : w551197 w sc Q (P.w321324 h η), w648824.w464626 ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.w514595 sc Q (P.w321324 h η))) := by
  obtain ⟨w591178, hC⟩ := w920300.v476208.w991620 hH
  refine ⟨w591178, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 hH ce
  refine ⟨max (max w591178 cF) 2, fun c hc => ?_⟩
  have w772902 : w591178 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w009678 : 2 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η M m q₃ hS hSt hm w339513 P hP
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hS.w712866
  have w767044 : (0 : ℝ) < h := by linarith
  have w646872 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w458178 := hSt.w910063
  have w799847 := hSt.w536597
  have w103363 : η ≤ 1 / 50 := w799847.trans (by norm_num)
  have hmN : m ≤ sc.n := by exact_mod_cast hm
  have w180309 : (7 : ℝ) ≤ sc.Y := sc.w581903
  have w285456 := hSt.ge
  have w671688 : Θ ≤ sc.T / 4 := by
    have h2 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) w009678).trans hSt.pow_le
    nlinarith
  have w335634 : 0 ≤ w355499 η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) w458178.le)
  have w737792 : ((w355499 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
  set K : ℕ := (w355499 η).toNat with w423438
  have w911907 : (K : ℤ) = w355499 η := Int.toNat_of_nonneg w335634
  have w205450 : (K : ℝ) = ((w355499 η : ℤ) : ℝ) := by rw [← w911907]; norm_cast
  have w445158 : Real.log 1.8 ≤ 0.7 := by
    have h1 : Real.log 1.8 ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have w033601 : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have w040200 : (K : ℝ) ≤ sc.T := by
    have h1 : Real.log 1.8 / η ≤ Real.log 1.8 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSt.eta w033601
    nlinarith
  have w491383 : (K : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right w737792 w458178
    have h2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    rw [w205450]; linarith
  have w124301 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have w535232 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    nlinarith [Real.exp_pos η]
  have w611488 : Real.exp ((K : ℝ) * η) ≤ 1.81 := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr w491383
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.81 := by linarith
  let g : w566519 := ⟨h, η, K, w767044, w458178, w103363⟩
  have hW : w386538 c sc g sc.T :=
    ⟨w040200, by show Real.exp ((K : ℝ) * η) ≤ sc.T; linarith [sc.w487912], hS.w712866, hS.w406919, hS.w659948,
      hS.w537392, hS.thin, hS.w272391⟩
  have hon : g.w616240 (P.w321324 h η) := w189047.w744601 hP g le_rfl w911907.ge
  have w399561 : ∀ j μ, P.w321324 h η j μ ≤ 1 := by
    intro j μ; unfold w189047.w321324; split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨fun Q _ hQ w497336 => ?_, fun Q _ hQ w497336 => ?_⟩
  · have heC : sc.e ≤ (sc.T ^ w591178)⁻¹ := by
      rw [hS.w314360]; exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 hce)
    have w106278 : w111917 w591178 sc g := ⟨⟨heC, hS.w669941⟩, w883580.w481519.w451129 hW w772902⟩
    have w094850 : (g.β * sc.T) ^ w591178 ≤ sc.G := (pow_le_pow_right₀ w646872 w772902).trans hS.w919198
    have w347995 : Real.exp ((K : ℝ) * g.η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
      have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) sc.w487912
      show Real.exp ((K : ℝ) * η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T)
      push_cast; linarith
    have w233463 : ∀ j μ, P.w321324 h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + K), μ ∈ g.w158275 i := by
      intro j μ w713276
      by_contra hno
      apply w713276
      apply hon.2 j μ
      intro i hi hμ
      exact hno ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simp only [zero_add]; exact hi⟩, hμ⟩
    have hq : ((2 : ℕ) : ℝ) ^ m * sc.T ^ w591178 ≤ Q := by
      have h1 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
        (pow_le_pow_right₀ (by norm_num) hmN).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      have h2 : sc.T ^ w591178 ≤ (h * sc.T) ^ c :=
        (pow_le_pow_left₀ w404670.le (by nlinarith) w591178).trans (pow_le_pow_right₀ w646872 w772902)
      have h3 : (2 : ℝ) ^ m * sc.T ^ w591178 ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul h1 h2 (pow_pos w404670 _).le (pow_nonneg (by linarith) _)
      push_cast; linarith
    exact hC w sc g w106278 w094850 2 Nat.prime_two (by push_cast; linarith [sc.w487912]) 0 K
      (Nat.zero_add K).le w347995 (P.w321324 h η) m hmN (w189047.w984150 hP h η) w399561 hon
      w233463 Q hq (w497336.trans w671688)
  · have w054732 : P.v364617 sc.n 0 (w355499 η) :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hmN.trans hj), hP.2.2.2⟩
    have w927910 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ w646872 hcF).trans hS.w919198
    have w674725 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
      have h2 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w646872 hcF
      have h3 : sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      show sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ Q
      linarith
    exact hF w sc g (w883580.w481519.w451129 hW hcF) w927910 hS.w314360 hS.w669941 (P.w321324 h η) Q
      (w189047.w984150 w054732 h η) hon w399561 w674725 w497336

end w920300.v599355.w594127.w016387
