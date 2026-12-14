module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M71756
public import P.M16091
public import P.M05341
public import P.M07908
public import P.M71805

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127.w049055

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w036162 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ]
      (q q₁ q₁' q₂ q₃ : ℕ) (a b : σ → w189047) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ (α : σ) (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → (Q : ℝ) ≤ q → Nonempty (w.w514595 sc Q ((b α).w321324 h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 hH ce
  refine ⟨cF + 3, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ w943200 w801927 em hy α Q _ w853793 hQq
  have hS := hy.w370779
  have hst := hy.step
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have hη : 0 < η := hst.w910063
  have w018422 : η ≤ 1 / 50 := by linarith [hst.w536597]
  have hh : 0 < h := lt_of_lt_of_le (pow_pos w404670 c) hS.w712866
  have w646872 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hS.w712866
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w646872 w857782
  have hΘ : 100 ≤ Θ := hst.ge
  have w134156 : Θ ^ 3 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 3 ≤ c)) hst.pow_le
  have w570746 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
  have w896916 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
  have w886000 : 100 * (Θ * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have w671688 : Θ ≤ sc.T := by nlinarith
  have w532320 : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hy.w721048
  set k₁ : ℤ := ⌈Real.log 2 / η⌉ with hk₁
  have hb := hy.w433576 α
  obtain ⟨hsr, w399561, w408410, -⟩ := w920300.w502244.w763012.w489515 (b α) hb hh hη w018422
  set g := w920300.w502244.w763012.w827927 hh hη w018422 k₀ k₁ with hg
  have hβ : g.β = h * Real.exp (k₀ * η) := rfl
  have w400209 : Real.exp (k₀ * η) ≤ 1 := by
    calc Real.exp (k₀ * η) ≤ Real.exp 0 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg w532320 hη.le)
      _ = 1 := Real.exp_zero
  have w592360 : 1 ≤ Real.exp (k₀ * η) * Θ := by
    have e1 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := e1.symm
      _ ≤ Real.exp (k₀ * η) * Θ := mul_le_mul_of_nonneg_left hy.w419725 (Real.exp_pos _).le
  have w869705 : 0 < g.β := g.w751549
  have w909999 : g.β ≤ h := by
    rw [hβ]
    calc h * Real.exp (k₀ * η) ≤ h * 1 := mul_le_mul_of_nonneg_left w400209 hh.le
      _ = h := mul_one h
  have w478804 : h ≤ g.β * Θ := by
    rw [hβ]
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * (Real.exp (k₀ * η) * Θ) := mul_le_mul_of_nonneg_left w592360 hh.le
      _ = h * Real.exp (k₀ * η) * Θ := by ring
  have w896986 : h ≤ sc.T * g.β := by
    calc h ≤ g.β * Θ := w478804
      _ ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w671688 w869705.le
      _ = sc.T * g.β := mul_comm _ _
  have w813904 : g.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right w909999 w404670.le
  have w720758 : (g.β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by positivity) w813904 cF).trans (pow_le_pow_right₀ w306346 (by omega))
  have w769614 : 0 ≤ k₁ := Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le)
  have w058584 : 0 ≤ k₁ - k₀ := by have := hy.w721048; omega
  have hKr : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg w058584
    exact_mod_cast h1
  have w714277 : (k₁ : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have w667311 := Real.log_two_lt_d9
  have w437485 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have w791716 : (k₁ : ℝ) ≤ Θ + 1 := by
    have w157548 : Real.log 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [inv_pos.2 hη]
    linarith [hst.eta]
  have w338568 : (k₁ : ℝ) * η ≤ 1 := by
    have h1 := mul_lt_mul_of_pos_right w714277 hη
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith [hst.w536597]
  have w848458 : -((k₀ : ℝ) * η) ≤ Θ := by
    linarith [Real.add_one_le_exp (-((k₀ : ℝ) * η)), hy.w419725]
  have w419618 : -(k₀ : ℝ) ≤ Θ * Θ := by
    have e : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by
      rw [neg_mul, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one]
    rw [e]
    calc -((k₀ : ℝ) * η) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right w848458 (inv_pos.2 hη).le
      _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hst.eta (by linarith)
  have w040200 : ((g.K : ℕ) : ℝ) ≤ sc.T := by
    show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKr]
    linarith
  have w675054 : Real.exp ((g.K : ℕ) * g.η) ≤ sc.T := by
    show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKr, sub_mul, sub_eq_add_neg, Real.exp_add]
    have h1 : Real.exp ((k₁ : ℝ) * η) ≤ 3 := by
      calc Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 w338568
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp ((k₁ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) ≤ 3 * Θ :=
          mul_le_mul h1 hy.w419725 (Real.exp_pos _).le (by norm_num)
      _ ≤ sc.T := by linarith
  have w874779 : sc.T ^ cF ≤ g.β := by
    have h1 : sc.T ^ cF * Θ ≤ g.β * Θ := by
      calc sc.T ^ cF * Θ ≤ sc.T ^ cF * sc.T := mul_le_mul_of_nonneg_left w671688 (by positivity)
        _ = sc.T ^ (cF + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
        _ ≤ h := hS.w712866
        _ ≤ g.β * Θ := w478804
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hW : w386538 cF sc g sc.T := by
    refine ⟨w040200, w675054, w874779, w720758.trans hS.w406919, w720758.trans hS.w659948, hS.w537392, ?_, hS.w272391⟩
    intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
    gcongr
  have hτ : g.β⁻¹ ≤ sc.τ := by
    refine le_trans ?_ hS.w849148
    rw [inv_eq_one_div, div_le_iff₀ w869705]
    calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ h⁻¹ * (sc.T * g.β) := mul_le_mul_of_nonneg_left w896986 (inv_pos.2 hh).le
      _ = sc.T * h⁻¹ * g.β := by ring
  have hm : r ≤ sc.n := by exact_mod_cast hy.r_le
  have w304839 : w849085 sc.n ((b α).w321324 h η) :=
    ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j (hm.trans hj)⟩
  have hY : 0 ≤ sc.Y ^ sc.n := by
    obtain ⟨w682678, w895930⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
    have w726002 : sc.lo ≤ sc.Y := ((sc.w694196 w682678 w895930).1).trans (sc.w694196 w682678 w895930).2
    have w971163 : 0 ≤ sc.lo := le_trans (by positivity) hS.w406919
    exact pow_nonneg (w971163.trans w726002) _
  have w538395 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    (mul_le_mul_of_nonneg_left w720758 hY).trans (hy.w909486.trans w853793)
  have w307765 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have w119461 : Real.log Q ≤ sc.T :=
    ((Real.log_le_log w307765 hQq).trans hy.w221366).trans w671688
  exact hF w sc g hW (w720758.trans hS.w919198) hS.w314360 hτ ((b α).w321324 h η) Q w304839 w408410 w399561 w538395 w119461

end w920300.v599355.w594127.w049055
