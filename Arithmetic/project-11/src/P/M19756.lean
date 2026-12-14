import P.M38777
import P.M42109

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

namespace w319818
variable {R : w348423 K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem w943139 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19

private theorem w692188 {Q : ℕ} (hQ : 16 ≤ Q) :
    2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h₁ : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂ : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2 * Q) ^ 38 * 2 := by gcongr
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := by gcongr
    _ = Q ^ 50 := by ring

theorem w230475 (h : K.w919035) (hs : w554842 K dep τ) (hg : w319818 R q m) :
    w380486 K q (R.v922057 q m) R.v761929 := by
  intro y e hy he w305054
  set Λ := R.v922057 q m
  obtain ⟨g, hoff, hdist⟩ := hg.w097448 h hs
  obtain ⟨-, -, -, -, w797374, -, -, w365464, -⟩ := v288354.w819794 w776761
      w464206 w982958.w485728
  have hsym : v288354.w672840 K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using w365464 K.level R.I R.v761929 g⁻¹ y e _ _ 1 w305054
      (w810262 h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm : w225675 (g • y).w219048 = w225675 y.w219048 := w444176.w969131 g hy.1
  have hY : 0 ≤ w225675 y.w219048 := w603083 _
  have hQ : 16 ≤ K.Q := le_trans (by norm_num) h.w118401
  have hk₁ := w943139 K.Q
  have hk₂ := w692188 hQ
  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 38 * K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃
  have w107816 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk₁
  have w742201 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk₂
  have w792315 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk₃
  have w977415 : √2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have w907243 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.level.w128037 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.w128037 := h.low.1
  have hD := h.w578368
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.w429866 10) hρ
  have hc : 2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ *
      K.D₀ :=
    calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.w194281
      _ ≤ K.J := div_le_self h.w705503.le (h.w429866 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hD.le hX
  have w866059 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2) ≤ K.level.w710886 :=
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.w710886 := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.level.w068945 <
      K.level.w473136.card := by
    apply h.w580372
    have e₁ := h.w473987 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.w473987 (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.w068945 ≤ 2 * (38 * K.Q) * K.μ := by
      gcongr
      exacts [h.w456622.1, h.w456622.2.1]
    rw [pow_one] at e₁
    nlinarith [h.w429866 10, h.w284973, h.w955518]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J := by
    have := h.w355061; have := h.w705503; positivity
  have ha' : 0 ≤ K.w717789 60 * K.J := mul_nonneg (h.w978070 60).le h.w705503.le
  have main := w797374 K.level R.I _ _ _ _ (hg.v739766 h hs) ha ha'
    (div_nonneg h.w705503.le (h.w108856 60).le) h.w456622.1 (2 * k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 w907243 w866059 hsym he hcard
  rw [w977415, hnorm] at main
  have hvol : (A.pl q).w907786 Λ = 0 := ((A.pl q).w453492 ((m : ℝ≥0) • R.y₀) 0).2.1
  have w707154 : (A.pl q).w907786 (g • Λ) = 0 := (A.w713460 q g _).1.trans hvol
  have hinv : w620020.w680012 d q (g • Λ) (g • y) = w620020.w680012 d q Λ y :=
    (w620020.w544116 A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((w620020.w927339 A d q _ _ w707154 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have w399197 : Real.log (q : ℕ) * (w225675 y.w219048 * dist (g • Λ) Λ) ≤
      2 * K.w717789 11 * K.J * w225675 y.w219048 :=
    calc _ ≤ Real.log (q : ℕ) * (w225675 y.w219048 * (m * (2 * (K.Q : ℝ) ^ 2 * K.w014017))) := by
          gcongr
      _ = (m * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.w014017) * w225675 y.w219048 := by ring
      _ ≤ K.w861225 * (2 * (K.Q : ℝ) ^ 2 * K.w014017) * w225675 y.w219048 := by
          have := h.w355061
          gcongr
          linarith [hg.hi, h.w169921.1]
      _ = 2 * K.w717789 11 * K.J * w225675 y.w219048 := by
          have h₁ := K.w760867 0
          rw [zero_add, K.w346492] at h₁
          rw [← h.w257874 (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2 * (K.Q : ℝ) ^ 2 * w225675 y.w219048) * h₁
  have w513829 := h.w705503
  have hE : ∀ {i j : ℕ}, i ≤ j → K.w717789 j * K.J ≤ K.w717789 i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.w216088 hij) w513829.le
  have w745764 : ∀ {i j : ℕ}, i < j → 100 * (K.w717789 j * K.J) ≤ K.w717789 i * K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.w057182 hij) w513829.le
  have c₀ : (K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2 ^ k ≤ K.w717789 11 * K.J :=
    calc _ ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (h.w108856 19) w107816
      _ = K.w717789 11 * K.J := by
          have := h.w955518.ne'
          rw [K.w057680]
          field_simp
  have c₁ : ((K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2 ^ k + 2 * (K.w717789 60 * K.J) +
      2 * K.w717789 11 * K.J) * w225675 y.w219048 ≤ K.w717789 10 * K.J * w225675 y.w219048 := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), w745764 (i := 10) (j := 11) (by norm_num),
      mul_pos (h.w978070 11) w513829]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J +
      2 * (K.w717789 60 * K.J)) ≤ (K.Q : ℝ) ^ 11 * K.w014017 * K.J := by
    have hP : 0 < K.w014017 * K.J := mul_pos h.w355061 w513829
    have b₁ : K.w717789 60 * K.J ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.w346492] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.w429866 8))).trans_eq (by ring)
    have b₂ := h.w473987 (i := 9) (j := 10) (by norm_num)
    have b₃ := h.w473987 (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152 * K.Q) * (3 * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.w014017 * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.w014017 * K.J) := by
          gcongr
          linarith [h.w108856 9]
      _ = (K.Q : ℝ) ^ 11 * K.w014017 * K.J := by ring
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J +
      2 * (K.w717789 60 * K.J)) * K.level.w675907 ≤ K.w717789 49 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J +
          2 * (K.w717789 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q : ℝ) ^ 11 * K.w014017 * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.w717789 49 * K.J := by
          have := h.w955518.ne'
          rw [K.w057680]
          field_simp
  have c₃ : K.w717789 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.w717789 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.w717789 60 * K.J := by
      rw [K.w057680, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left w513829.le h.w416030
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      w745764 (i := 40) (j := 41) (by norm_num), mul_pos (h.w978070 41) w513829]
  linarith [mul_le_mul_of_nonneg_right hB he]

end w319818

end w403962.w816080
