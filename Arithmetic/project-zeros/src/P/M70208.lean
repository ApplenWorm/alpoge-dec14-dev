module
public import P.M91130
public import P.M07908
public import P.M71805
public import P.M44134

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w527624

open w883580 w357961 w357961.w080701 w903466 w920300.Base

theorem w746573 {η : ℝ} {m i kl w202795 : ℕ} (hη : 0 < η) (hm : 1 ≤ m) (w407437 : Real.log 2 / η ≤ w202795) :
    (w891380 η m i).v364617 m (-(kl : ℤ)) w202795 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [w891380, v599355.v407895]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h1 : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have h2 := div_le_div_of_nonneg_right (by linarith : (i : ℝ) + j ≤ i + j') hm0.le
      linarith
    · exact le_rfl
  · intro j k
    simp only [w891380, v599355.v407895]
    split_ifs
    · rw [Real.toNNReal_le_one]
      have : 0 ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · intro j k hj
    simp only [w891380, v599355.v407895]
    split_ifs
    · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hm0]
      have h1 : (m : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ i := by positivity
      linarith
    · rfl
  · intro j k w713276
    have hb : v599355.w864605 η k := by
      by_contra hb
      exact w713276 (by simp [w891380, hb])
    obtain ⟨h1, h2⟩ := hb
    constructor
    · have w532320 : (0 : ℤ) ≤ k := by
        by_contra hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      omega
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have w911673 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have h7 : (k : ℝ) < ((w202795 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h7

theorem w227747 (hH : w883580.w416668) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (C : ℕ) (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ),
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.w514595 sc Q ((w891380 η m i).w321324 h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := w502244.w763012.w244194 hH ce
  refine ⟨max (2 * cF) 1, fun c hc => ?_⟩
  intro C B x w sc h η ε Θ m κ kl w202795 N R hS Q _ hQ h3 w119461 i
  have w633040 : 2 * cF ≤ c := le_trans (le_max_left _ _) hc
  have hcF : cF ≤ c := by omega
  have w978939 := hS.w370779
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) w978939.w712866
  have w767044 : 0 < h := hS.hh
  have w306346 : 1 ≤ h * sc.T := by nlinarith
  have w458178 : 0 < η := hS.hη
  have w103363 : η ≤ 1 / 50 := hS.w018422
  have w722820 : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.w654244]; norm_num)
    have h1 := (sc.w694196 P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ w306346) w978939.w406919
    linarith [h1.1, h1.2]
  have w731111 : w502244.w763012.w827927 w767044 w458178 w103363 (-(kl : ℤ)) (w202795 : ℤ) = hS.w623496 := by
    simp only [w437033.w623496, w539914, w502244.w763012.w827927]
    congr 1
    · push_cast
      ring_nf
    · first
        | omega
        | (rw [show ((w202795 : ℤ) - -(kl : ℤ)) = ((kl + w202795 : ℕ) : ℤ) by push_cast; ring]
           exact Int.toNat_natCast _)
  have w909999 : hS.w623496.β ≤ h := by
    simp only [w437033.w623496, w539914]
    have w794563 : (0 : ℝ) ≤ kl * η := by positivity
    have : Real.exp (-(kl * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have w814361 : 0 < hS.w623496.β := hS.w623496.w751549
  have w407437 : Real.log 2 / η ≤ w202795 := by rw [hS.w510850]; exact Nat.le_ceil _
  obtain ⟨hIs, hle, w408410, -⟩ := w502244.w763012.w489515 (w891380 η m i) (w746573 w458178 hS.m_pos w407437)
    w767044 w458178 w103363
  rw [w731111] at w408410
  have w545690 : w849085 sc.n ((w891380 η m i).w321324 h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hS.w206267 hj)⟩
  have w813904 : 0 ≤ hS.w623496.β * sc.T := by positivity
  have hB : (hS.w623496.β * sc.T) ^ cF ≤ (h * sc.T) ^ cF :=
    pow_le_pow_left₀ w813904 (mul_le_mul_of_nonneg_right w909999 (by linarith)) cF
  have hG : (hS.w623496.β * sc.T) ^ cF ≤ sc.G := by
    rcases le_total (hS.w623496.β * sc.T) 1 with w399561 | w750685
    · exact le_trans (pow_le_one₀ w813904 w399561) (le_trans (one_le_pow₀ w306346) w978939.w919198)
    · exact le_trans (pow_le_pow_right₀ w750685 hcF) hS.w720465
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have w307765 : (0 : ℝ) < Q := by linarith
  have w515559 : 0 < sc.Y ^ sc.n := by positivity
  have hA : (sc.Y ^ sc.n) ^ 3 ≤ (Q : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) w307765, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have w347809 : ((hS.w623496.β * sc.T) ^ cF) ^ 2 ≤ (Q : ℝ) := by
    calc ((hS.w623496.β * sc.T) ^ cF) ^ 2 ≤ ((h * sc.T) ^ cF) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ = (h * sc.T) ^ (2 * cF) := by rw [← pow_mul, Nat.mul_comm cF 2]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w306346 w633040
      _ ≤ Q := hQ
  have w538395 : sc.Y ^ sc.n * (hS.w623496.β * sc.T) ^ cF ≤ Q := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) w307765.le ?_
    calc (sc.Y ^ sc.n * (hS.w623496.β * sc.T) ^ cF) ^ 6
        = ((sc.Y ^ sc.n) ^ 3) ^ 2 * (((hS.w623496.β * sc.T) ^ cF) ^ 2) ^ 3 := by ring
      _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) (pow_le_pow_left₀ (by positivity) w347809 3)
          (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 5 := by ring
      _ ≤ (Q : ℝ) ^ 6 := pow_le_pow_right₀ w146387 (by norm_num)
  have w154330 : Real.log Q ≤ sc.T := by
    refine le_trans w119461 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc hS.w623496 (v359527.w134787.w377994.w451129 hcF hS.wide) hG w978939.w314360 hS.w437426 _ Q w545690 w408410 hle
    w538395 w154330

end w920300.Base.w527624
