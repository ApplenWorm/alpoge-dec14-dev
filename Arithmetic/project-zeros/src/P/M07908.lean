module

public import P.M52190
public import P.M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w763012

open w883580 w357961 w357961.w080701 w357961.w903466

theorem w244194 (hH : w416668) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w386538 cF sc g sc.T →
      (g.β * sc.T) ^ cF ≤ sc.G → sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n b → g.w616240 b → (∀ m μ, b m μ ≤ 1) →
        sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q → Real.log q ≤ sc.T → Nonempty (w.w514595 sc q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w sc g hW hG he w665466 b q _ hb w408410 hle w046396 w142431
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  obtain ⟨-, w491383, w971392, hlo, -, -, -, -⟩ := id hW
  have w195375 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le w971392
  have w813904 : 1 < g.β * sc.T := by nlinarith
  have w300150 : 0 < g.β * sc.T := by linarith
  have w816214 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ w813904.le (by omega)
  have w485854 : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ w857782 (by omega)
  have w231552 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375.le) _
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.w694196 P hP).2
  have hW' : w386538 cH sc g sc.T := w386538.w635123 hW w857782 (by omega)
  have w171581 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left w816214 (pow_nonneg hY _)).trans w046396
  have w190203 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp w190203).1 w142431
  obtain ⟨J⟩ := hS w sc g hW' b q hb w408410 hle w171581 hq'
  have hR : sc.T ^ cH ≤ sc.G := w485854.trans (w231552.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ w195375.le (by omega)) w485854 (by positivity) (by positivity)
  have w681963 : (sc.T ^ a)⁻¹ ≤ sc.e := he.ge
  have hτ : sc.τ ≤ (sc.T ^ (4 * a + 4))⁻¹ := by
    have h1 := sc.w840497
    rw [he] at h1
    have h2 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      congr 2
      ring
    rwa [h2] at h1
  obtain ⟨J', -⟩ := w178017.w223076.mono w J hR hB w681963 hτ w681963
  refine ⟨{ tow223076 := J', w321324 := hb, le_one := hle, supp := ?_, hat := ?_, w221366 := w142431 }⟩
  · intro m μ hμ
    obtain ⟨i, hi, w494011⟩ : ∃ i < g.K, μ ∈ g.w158275 i := by
      by_contra w713276
      push_neg at w713276
      exact hμ (w408410.2 m μ w713276)
    obtain ⟨w353163, w592289⟩ := w494011
    have hη := g.w890138
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := w592289
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans w491383
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ w813904 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ w813904.le (by omega)
    have w814361 : 0 < g.β := by linarith
    have w754179 : 10 * g.β ≤ (g.β * sc.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      have w414016 : (10 : ℝ) ≤ sc.T * sc.T := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (sc.T * sc.T) := mul_le_mul_of_nonneg_left w414016 w814361.le
        _ ≤ (g.β * g.β) * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left w814361.le w195375.le) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc.T) ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul w665466 w046396 (by positivity) sc.w282656.le

end w920300.w502244.w763012
