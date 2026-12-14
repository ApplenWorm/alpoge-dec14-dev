module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M83958
public import P.M18009
public import P.M07908
public import P.M72443

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763.w857529

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w055770 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em →
    w648824.w841544 sc ∧ ∀ P : w189047, P.v364617 r k₀ ⌈Real.log 2 / η⌉ →
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
        ∃ ζ : w551197 w sc Q (P.w321324 h η), w648824.w464626 ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.w514595 sc Q (P.w321324 h η))) := by
  refine ⟨20, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 hH ce
  refine ⟨max (cF + 11) 2500, fun c hc => ?_⟩
  have hcF : cF + 11 ≤ c := le_trans (le_max_left _ _) hc
  have w877951 : 2500 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η β m r σ₀ _ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em hY
  have hS := hY.w370779
  have hSt := hY.step
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hS.w712866
  have w767044 : (0 : ℝ) < h := by linarith
  have w646872 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w458178 := hSt.w910063
  have w799847 := hSt.w536597
  have w103363 : η ≤ 1 / 50 := w799847.trans (by norm_num)
  have w285456 := hSt.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w731313 : Θ ^ c ≤ sc.T := hSt.pow_le
  have w155282 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w731313
  have w671688 : Θ ≤ sc.T / 4 := by
    have h1 : 4 * Θ ≤ Θ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have w183414 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w731313
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num] at h2 ⊢
    rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h2
  have w351038 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hk₀ : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hY.w721048
  have w354342 := hY.w419725
  have hlk : -((k₀ : ℝ) * η) ≤ Real.log Θ := by
    rw [← Real.log_exp (-((k₀ : ℝ) * η))]
    exact Real.log_le_log (Real.exp_pos _) w354342
  have hw0 : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) w458178)
  set K : ℕ := (⌈Real.log 2 / η⌉ - k₀).toNat with w423438
  have w911907 : (K : ℤ) = ⌈Real.log 2 / η⌉ - k₀ := Int.toNat_of_nonneg (by have := hY.w721048; omega)
  have w205450 : (K : ℝ) = ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) - k₀ := by
    have h1 : ((K : ℤ) : ℝ) = ((⌈Real.log 2 / η⌉ - k₀ : ℤ) : ℝ) := by rw [w911907]
    push_cast at h1
    exact h1
  have hceil : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have w491383 : (K : ℝ) * η ≤ Real.log 2 + η + Real.log Θ := by
    have h1 : (K : ℝ) * η < (Real.log 2 / η + 1) * η - k₀ * η := by
      rw [w205450, sub_mul]; linarith [mul_lt_mul_of_pos_right hceil w458178]
    have h2 : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have w124301 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have w535232 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    have h2 : Real.exp η ≤ 1 / (1 - η) := by rw [le_div_iff₀ h1]; exact w124301
    have h3 : 1 / (1 - η) ≤ 1.0002 := by rw [div_le_iff₀ h1]; linarith
    exact h2.trans h3
  have w611488 : Real.exp ((K : ℝ) * η) ≤ 3 * Θ := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 2 + η + Real.log Θ) := Real.exp_le_exp.mpr w491383
      _ = 2 * Real.exp η * Θ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
      _ ≤ 3 * Θ := by
          have := mul_le_mul_of_nonneg_right w535232 (by linarith : (0 : ℝ) ≤ Θ)
          linarith
  have w268732 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w198273 : η⁻¹ ≤ Θ := hSt.eta
  have w667311 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have w040200 : (K : ℝ) ≤ sc.T := by
    have w062960 : -(k₀ : ℝ) ≤ Real.log Θ * η⁻¹ := by
      rw [le_mul_inv_iff₀ w458178]; linarith
    have h1 : (K : ℝ) < Real.log 2 * η⁻¹ + 1 + Real.log Θ * η⁻¹ := by
      rw [w205450]; linarith [div_eq_mul_inv (Real.log 2) η]
    have h2 : Real.log 2 * η⁻¹ ≤ 0.7 * Θ := mul_le_mul w667311 w198273 (inv_nonneg.mpr w458178.le) (by norm_num)
    have h3 : Real.log Θ * η⁻¹ ≤ (Θ - 1) * Θ := mul_le_mul w268732 w198273 (inv_nonneg.mpr w458178.le) (by linarith)
    linarith
  have w814361 : 0 < h * Real.exp ((k₀ : ℝ) * η) := mul_pos w767044 (Real.exp_pos _)
  let w779923 : w566519 := ⟨h * Real.exp ((k₀ : ℝ) * η), η, K, w814361, w458178, w103363⟩
  have w909999 : w779923.β ≤ h := by
    have h1 : Real.exp ((k₀ : ℝ) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_le_mul_of_nonneg_right hk₀ w458178.le
      simpa using this)
    show h * Real.exp ((k₀ : ℝ) * η) ≤ h
    exact mul_le_of_le_one_right w767044.le h1
  have w478804 : h ≤ w779923.β * Θ := by
    have h1 : Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : h = h * Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) := by rw [mul_assoc, h1, mul_one]
    show h ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ
    calc h = _ := h2
      _ ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ := mul_le_mul_of_nonneg_left w354342 w814361.le
  have w320978 : h ≤ w779923.β * sc.T := w478804.trans (mul_le_mul_of_nonneg_left (by linarith) w814361.le)
  have w874779 : sc.T ^ cF ≤ w779923.β := by
    have h1 : sc.T ^ cF * sc.T ≤ sc.T ^ c := by rw [← pow_succ]; exact pow_le_pow_right₀ w857782 (by omega)
    have h2 : sc.T ^ cF * sc.T ≤ w779923.β * sc.T := (h1.trans hS.w712866).trans w320978
    exact le_of_mul_le_mul_right h2 w404670
  have w842167 : (1 : ℝ) ≤ w779923.β * sc.T := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ w857782).trans w874779) w857782
  have w064828 : w779923.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right w909999 w404670.le
  have w462571 : ∀ n : ℕ, n ≤ c → (w779923.β * sc.T) ^ n ≤ (h * sc.T) ^ c := fun n hn =>
    (pow_le_pow_left₀ (by linarith) w064828 n).trans (pow_le_pow_right₀ w646872 hn)
  have hW : w386538 cF sc w779923 sc.T := by
    refine ⟨w040200, w611488.trans (by linarith), w874779, (w462571 cF (by omega)).trans hS.w406919,
      (w462571 cF (by omega)).trans hS.w659948, hS.w537392, ?_, hS.w272391⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (w779923.β * sc.T) ^ cF ≤ sc.G := (w462571 cF (by omega)).trans hS.w919198
  have hτ : w779923.β⁻¹ ≤ sc.τ := by
    have h1 : h * sc.T⁻¹ ≤ w779923.β := by rw [← div_eq_mul_inv, div_le_iff₀ w404670]; exact w320978
    have h2 := inv_anti₀ (by positivity) h1
    exact (h2.trans (le_of_eq (by rw [mul_inv, inv_inv, mul_comm]))).trans hS.w849148
  have hrn : r ≤ sc.n := by exact_mod_cast hY.r_le
  have w365556 : ∀ P : w189047, P.v364617 r k₀ ⌈Real.log 2 / η⌉ → ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 →
      Real.log Q ≤ sc.T → Nonempty (w.w514595 sc Q (P.w321324 h η)) := by
    intro P hP Q _ hQ w497336
    have w524494 : (P.shift (-k₀)).v364617 r 0 (⌈Real.log 2 / η⌉ - k₀) := by
      refine ⟨fun k => hP.1 (k - -k₀), fun j k => hP.2.1 j (k - -k₀), fun j k hj => hP.2.2.1 j (k - -k₀) hj,
        fun j k w713276 => ?_⟩
      obtain ⟨a, b⟩ := hP.2.2.2 j (k - -k₀) w713276
      constructor <;> omega
    have hst : (P.shift (-k₀)).w321324 (h * Real.exp ((k₀ : ℝ) * η)) η = P.w321324 h η := by
      rw [← w189047.w368757 P w814361 w458178 (-k₀)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, show (k₀ : ℝ) * η + ((-k₀ : ℤ) : ℝ) * η = 0 by push_cast; ring,
        Real.exp_zero, mul_one]
    have hon : w779923.w616240 (P.w321324 h η) := by
      have h1 := w189047.w744601 w524494 w779923 le_rfl (show ⌈Real.log 2 / η⌉ - k₀ ≤ ((K : ℕ) : ℤ) from w911907.ge)
      rwa [show w779923.β = h * Real.exp ((k₀ : ℝ) * η) from rfl, show w779923.η = η from rfl, hst] at h1
    have w054732 : P.v364617 sc.n k₀ ⌈Real.log 2 / η⌉ :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hrn.trans hj), hP.2.2.2⟩
    have w399561 : ∀ j μ, P.w321324 h η j μ ≤ 1 := by
      intro j μ; unfold w189047.w321324; split_ifs
      · exact hP.2.1 _ _
      · exact zero_le_one
    have w597482 : 0 ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [sc.w581903]) _
    have w674725 : sc.Y ^ sc.n * (w779923.β * sc.T) ^ cF ≤ Q := by
      have h1 : (w779923.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ c := by
        calc (w779923.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ cF * (h * sc.T) ^ 11 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) w064828 _) (pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w420040) _)
                (by positivity) (by positivity)
          _ = (h * sc.T) ^ (cF + 11) := by rw [pow_add]
          _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w646872 hcF
      have h2 : sc.Y ^ sc.n * (w779923.β * sc.T) ^ cF * sc.T ^ 11 ≤ Q * sc.T ^ 11 := by
        calc _ = sc.Y ^ sc.n * ((w779923.β * sc.T) ^ cF * sc.T ^ 11) := by ring
          _ ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := mul_le_mul_of_nonneg_left     h1 w597482
          _ ≤ q₁ := hY.w530112
          _ ≤ Q * sc.T ^ 11 := hQ
      exact le_of_mul_le_mul_right h2 (by positivity)
    exact hF w sc w779923 hW hG hS.w314360 hτ (P.w321324 h η) Q (w189047.w984150 w054732 h η) hon w399561 w674725 w497336
  have w889606 : w648824.w841544 sc := by
    refine ⟨?_, hSt.w370372.trans w183414, ?_⟩
    · have h0 : (10 : ℝ) ^ 2 ≤ Θ := by norm_num; linarith
      calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := (pow_mul (10 : ℝ) 2 2500 :)
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h0 2500
        _ ≤ Θ ^ c := pow_le_pow_right₀ w650868 w877951
        _ ≤ sc.T := w731313
    · rw [hS.w314360, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg w404670.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hce)
  refine ⟨w889606, fun P hP => ⟨fun Q _ hQ w497336 => ?_, fun Q _ hQ w497336 => w365556 P hP Q hQ (w497336.trans w351038)⟩⟩
  obtain ⟨J⟩ := w365556 P hP Q hQ (w497336.trans (w671688.trans (by linarith)))
  obtain ⟨ζ, -, hζ⟩ := w920300.w648824.w985539 w889606 (w497336.trans w183414) J
  exact ⟨ζ, hζ⟩

end w920300.v599355.w457763.w857529
