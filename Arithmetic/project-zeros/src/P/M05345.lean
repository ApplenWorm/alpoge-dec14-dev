module

public import P.M19124
public import P.M52190
public import P.M07908
public import P.M32319
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w226210 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem w021797 {T η ε : ℝ} {kl w202795 : ℕ} (hT : 100 ≤ T) (hη : 0 < η) (w018422 : η ≤ 1 / 10)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) (w794563 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ∃ q₀ : ℕ, q₀.Prime ∧ (q₀ : ℝ) ≤ 10 / ε ∧ Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w316566 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have w376066 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg w316566
  have h1 : (w202795 : ℝ) * η < Real.log 2 + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg w203211 hη.le)
    rw [← w407437] at hc
    calc (w202795 : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log 2 + η := by field_simp
  have h2 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg w376066 hη.le)
    rw [← w794563] at hc
    calc (kl : ℝ) * η < (Real.log ε⁻¹ / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log ε⁻¹ + η := by field_simp
  have hsum : ((kl + w202795 : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
    push_cast
    linarith
  have w347995 : Real.exp (2 * η) ≤ 1.24 := by
    have hx : |2 * η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_le] at h
    nlinarith
  have hE : Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := by
    calc Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 2 * η) :=
          Real.exp_le_exp.2 hsum.le
      _ = ε⁻¹ * 2 * Real.exp (2 * η) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * 1.24 := by gcongr
  have hn₀ : ⌈3 / ε⌉₊ ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 / ε⌉₊ hn₀
  have hp3 : 3 / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have w460302 : (p : ℝ) ≤ 10 / ε := by
    have hp2 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℕ) := by exact_mod_cast hle
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 / ε)
    have w560937 : 40 ≤ 4 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have w754179 : (10 : ℝ) / ε = 2 * (3 / ε) + 4 / ε := by ring
    linarith
  refine ⟨p, hp, w460302, ?_⟩
  have hT' : (0.99 : ℝ) ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have w513758 := inv_pos.2 hε
  calc Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := hE
    _ ≤ 3 / ε * 0.99 := by
        rw [div_eq_mul_inv]
        nlinarith
    _ ≤ p * (1 - 1 / T) := mul_le_mul hp3 hT' (by norm_num) (by positivity)

theorem w397645 {c c' : ℕ} {sc : w816080} {g : w566519} (hR : w111917 c sc g) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    (hc : c' ≤ c) : w111917 c' sc g ∧ (g.β * sc.T) ^ c' ≤ sc.G := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  obtain ⟨⟨he, hτ⟩, hW⟩ := hR
  obtain ⟨-, -, w971392, -, -, -, -, -⟩ := id hW
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w971392
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  refine ⟨⟨⟨he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hc)), hτ⟩, w386538.w635123 hW w857782 hc⟩,
    (pow_le_pow_right₀ w813904 hc).trans hG⟩

theorem w929392 (hH : w883580.w416668) : ∃ w591178 : ℕ, ∀ c : ℕ, w591178 ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (ε : ℝ) (i₀ kl w202795 m : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → 10 / ε ≤ sc.T → kl ≤ i₀ → i₀ + w202795 ≤ g.K →
      w202795 = ⌈Real.log 2 / g.η⌉₊ → kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ a : ℕ → ℝ → ℝ≥0, w883580.w849085 m a → g.w616240 a → (∀ j μ, a j μ ≤ 1) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i) →
      ∃ ζ : w551197 w sc q a, w648824.w464626 ζ := by
  obtain ⟨w591178, hC⟩ := w920300.v476208.w991620 hH
  refine ⟨w591178, fun c hc w sc g hR hG ε i₀ kl w202795 m hε hε' hη w613175 w667721 hK w407437 w794563 hm q _ hq hlq a ha w350689 w408410 w054873 =>
    ?_⟩
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  obtain ⟨hR', hG'⟩ := w397645 hR hG hc
  obtain ⟨q₀, hq₀, w054717, w354342⟩ := w021797 sc.w487912 g.w890138 hη hε hε' w407437 w794563
  have hLK : i₀ - kl + (kl + w202795) = i₀ + w202795 := by omega
  refine hC w sc g hR' hG' q₀ hq₀ (w054717.trans w613175) (i₀ - kl) (kl + w202795) (by omega) w354342 a m hm ha w408410 w350689
    (by rw [hLK]; exact w054873) q ?_ hlq
  calc (q₀ : ℝ) ^ m * sc.T ^ w591178 ≤ (10 / ε) ^ m * sc.T ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) w054717 m) (pow_le_pow_right₀ w857782 hc) (by positivity)
          (by positivity)
    _ ≤ q := hq

theorem w006067 (hH : w883580.w416668) (a : ℕ) : ∃ cF : ℕ, ∀ c : ℕ, cF ≤ c →
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) →
    ∀ m : ℕ, m ≤ sc.n → ∀ b : ℕ → ℝ → ℝ≥0, w883580.w849085 m b → g.w616240 b → (∀ j μ, b j μ ≤ 1) →
    ∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.w514595 sc Q b) := by
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 hH a
  refine ⟨cF, fun c hc w sc g hW hG he hτ w046396 m hm b hb w408410 hb1 Q _ w328297 w109546 => ?_⟩
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  obtain ⟨-, -, w971392, -, -, -, -, -⟩ := id hW
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w971392
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have hW' : w386538 cF sc g sc.T := w386538.w635123 hW w857782 hc
  have hG' : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ w813904 hc).trans hG
  obtain ⟨w055743, w224255, w244723, w872332⟩ := id hb
  have w811083 : w883580.w849085 sc.n b := ⟨w055743, w224255, w244723, fun j hj => w872332 j (hm.trans hj)⟩
  have w307765 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.w694196 P hP).2
  have w171581 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 hc) (pow_nonneg hY _)
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := w046396
      _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.2 w328297
      _ = Q := Real.exp_log w307765
  have w119461 : Real.log Q ≤ sc.T := by
    refine w109546.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc g hW' hG' he hτ b Q w811083 w408410 hb1 w171581 w119461

def w332475 (w : w883580.w178017) (sc : w816080) (g : w566519) (i₀ kl w202795 m q : ℕ) [NeZero q] : Prop :=
  ∀ a : ℕ → ℝ → ℝ≥0, w883580.w849085 m a → g.w616240 a → (∀ j μ, a j μ ≤ 1) →
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i) →
    (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.w514595 sc Q a)) ∧ ∃ ζ : w551197 w sc q a, w648824.w464626 ζ

theorem w457325 (hH : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g → w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc →
    ∀ (Θ ε : ℝ) (i₀ kl w202795 m : ℕ), 100 ≤ Θ → Θ ^ c ≤ sc.T → sc.n * Real.log sc.Y ≤ Θ → 0 < ε → ε ≤ 1 / 10 →
      ε⁻¹ ≤ Θ → g.η ≤ 1 / 10 → kl ≤ i₀ → i₀ + w202795 ≤ g.K → w202795 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 → w332475 w sc g i₀ kl w202795 m q := by
  obtain ⟨w591178, hC⟩ := w929392 hH
  refine ⟨w591178, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := w006067 hH ce
  refine ⟨max (max w591178 cF) 4000, fun c hc w sc g hR hW hG he w889606 Θ ε i₀ kl w202795 m hΘ w671688 w981415 hε hε' w886349 hη w667721 hK
    w407437 w794563 hm q _ hq hlq => ?_⟩
  intro b hb w408410 hb1 w054873
  have w772902 : w591178 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w148024 : 4000 ≤ c := le_trans (le_max_right _ _) hc
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  obtain ⟨-, -, w971392, hlo, -, -, -, -⟩ := id hW
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w971392
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have w726002 : sc.lo ≤ sc.Y := ((sc.w694196 P hP).1).trans (sc.w694196 P hP).2
  have w722820 : 1 ≤ sc.Y := ((one_le_pow₀ w813904).trans hlo).trans w726002
  have w597482 : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.w098468
  have w155282 : Θ ^ 2 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := w226210 (j := 2) (r := 2000) (by linarith : (1 : ℝ) ≤ Θ) w671688 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have w515559 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (Real.log (sc.Y ^ sc.n)) := (Real.exp_log (pow_pos w597482 _)).symm
      _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 w981415
  have w046396 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := by
    have h1 : (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n := (hlo.trans w726002).trans (le_self_pow₀ w722820 (by omega))
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp Θ * Real.exp Θ :=
          mul_le_mul w515559 (h1.trans w515559) (by positivity) (by positivity)
      _ = Real.exp (2 * Θ) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
  have w613175 : 10 / ε ≤ sc.T := by
    have h1 : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]
      linarith
    have h2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    nlinarith
  have w094850 : (g.β * sc.T) ^ w591178 ≤ sc.G := (pow_le_pow_right₀ w813904 w772902).trans hG
  have w075690 : (10 / ε) ^ m * sc.T ^ w591178 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 w772902) (by positivity)) hq
  exact ⟨hF c hcF w sc g hW hG he hR.1.2 w046396 m hm b hb w408410 hb1,
    hC w591178 le_rfl w sc g hR w094850 ε i₀ kl w202795 m hε hε' hη w613175 w667721 hK w407437 w794563 hm q w075690 hlq b hb w408410 hb1 w054873⟩

end w920300.v193216.w058697
