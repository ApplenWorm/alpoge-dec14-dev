module

public import P.M24752
public import P.M52190
public import P.M59124

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w855291

open w883580 w357961 w357961.w080701 w903466

theorem w836951 {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) {m k c : ℕ} (hm : 1 ≤ m)
    (w062960 : m * k ≤ c) : (b * u ^ m) ^ k ≤ (b * u) ^ c := by
  have hbu : 1 ≤ b * u := one_le_mul_of_one_le_of_one_le hb hu
  have hk : k ≤ m * k := by nlinarith
  calc (b * u ^ m) ^ k = b ^ k * u ^ (m * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ b ^ (m * k) * u ^ (m * k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) (by positivity)
    _ = (b * u) ^ (m * k) := by rw [mul_pow]
    _ ≤ (b * u) ^ c := pow_le_pow_right₀ hbu w062960

theorem w601877 {ω : v052466} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.v820467 Y ζ) (hζ : ζ ≤ ζ') : ω.v820467 Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem w498222 (sc : w816080) : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.w654244
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (sc.w694196 P hP).1.trans (sc.w694196 P hP).2

theorem w361700 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ Real.exp T) : x ≤ Real.exp (T / 2) := by
  have h2 : Real.exp T = Real.exp (T / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h
  exact (pow_le_pow_iff_left₀ hx (Real.exp_pos _).le (by norm_num)).mp h

theorem w635191 (hS : w416668) (cF N : ℕ) (hcF : 1 ≤ cF) (hN : 2 ≤ N) : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∃ sc' : w816080, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ N ∧
      sc'.e = (sc'.T ^ cF)⁻¹ ∧ sc.e ≤ sc'.e ∧ sc'.G = sc.G ∧ sc'.τ = sc.τ ∧ w111917 cF sc' g ∧
      sc.Y ^ sc.n * (g.β * sc'.T) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2) ∧
      4 * g.β * Real.exp (sc.T / 2) ≤ Real.exp (3 * sc.T / 2) ∧
      ∀ (a : ℕ → ℝ → ℝ≥0) (Q₂ : ℕ) [NeZero Q₂], w849085 sc.n a → g.w616240 a → (∀ j μ, a j μ ≤ 1) →
        Real.exp (3 * sc.T / 2) ≤ Q₂ → (Q₂ : ℝ) ≤ Real.exp (2 * sc.T) → Nonempty (w.w514595 sc' Q₂ a) := by
  obtain ⟨cH, hH⟩ := w334618 hS
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ N * cF := by nlinarith
  have hNM : N ≤ N * cF := by nlinarith
  have h0 : 0 ≤ N * cF * cH := Nat.zero_le _
  have hcM : N * cF ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have w133564 : N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have w813528 : N * cF + N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have w148024 : N * (cF * 4) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have w702812 : N * cF * cH ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have w043231 : N * cF * (cH * 2) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have w009678 : 2 ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  refine ⟨4 * (N * cF * (cH + 1)), fun w sc g hR w568790 => ?_⟩
  obtain ⟨⟨he, w665466⟩, hK, w491383, w874779, hlo, hΛ, hfl, w223238, w594193⟩ := hR
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w726002 := w498222 sc
  have w797787 : (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) ≤ sc.Y := hlo.trans w726002
  have w722820 : 1 ≤ sc.Y := (one_le_pow₀ w320978).trans w797787
  have w597482 : 0 < sc.Y := by linarith
  have w515559 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos w597482 _)]
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr sc.w746105
  have w356727 : sc.Y ≤ Real.exp sc.T :=
    (le_self_pow₀ w722820 (by have := sc.w098468; omega)).trans w515559
  have w437218 : sc.T ≤ sc.T ^ N := le_self_pow₀ w857782 (by omega)
  have w789382 : sc.T ^ N ≤ sc.T ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ w857782 w133564
  have w236722 : sc.T ^ (4 * (N * cF * (cH + 1))) ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) :=
    pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375) _
  have w843091 : sc.T ^ N ≤ sc.G := w789382.trans (w236722.trans w568790)
  have w041381 : 0 < sc.T ^ N := pow_pos w404670 N
  have he0 : 0 < ((sc.T ^ N) ^ cF)⁻¹ := inv_pos.mpr (pow_pos w041381 cF)
  have w004911 : ((sc.T ^ N) ^ cF)⁻¹ ≤ 1 / sc.T ^ N := by
    rw [one_div]
    exact inv_anti₀ w041381 (le_self_pow₀ (one_le_pow₀ w857782) (by omega))
  have hee : sc.e ≤ ((sc.T ^ N) ^ cF)⁻¹ := by
    refine he.trans ?_
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 hcM)
  have w251178 : sc.e / sc.T ≤ ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N := by
    have h1 : ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N = (sc.T ^ (N * cF + N))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_add]
    rw [h1]
    calc sc.e / sc.T ≤ sc.e := div_le_self sc.w126749.le w857782
      _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
      _ ≤ (sc.T ^ (N * cF + N))⁻¹ := inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 w813528)
  have hτ' : sc.τ ≤ (((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N) ^ 4 :=
    sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le) w251178 4)
  have w827815 : (sc.G / ((sc.T ^ N) ^ cF)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have w736210 : 0 ≤ sc.G := by linarith [sc.w935568]
    refine le_trans ?_ sc.w659948
    exact pow_le_pow_left₀ (div_nonneg w736210 he0.le) (div_le_div_of_nonneg_left w736210 sc.w126749 hee) 20
  let sc' : w816080 :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ N, e := ((sc.T ^ N) ^ cF)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, w694196 := sc.w694196, w098468 := sc.w098468, w746105 := sc.w746105.trans w437218,
      w487912 := sc.w487912.trans w437218, w935568 := w843091, w126749 := he0, w174030 := w004911, w282656 := sc.w282656,
      w840497 := hτ', w659948 := w827815 }
  have w944431 : (sc.T ^ N) ^ cF = sc.T ^ (N * cF) := (pow_mul _ _ _).symm
  have w070093 : sc.T ≤ sc.T ^ (N * cF) := le_self_pow₀ w857782 (by omega)
  have w924517 : ∀ k : ℕ, N * cF * k ≤ 4 * (N * cF * (cH + 1)) →
      sc.ω.v820467 ⌊sc.lo⌋₊ ((sc.T ^ (N * cF)) ^ k)⁻¹ := by
    intro k hk
    refine w601877 w223238 (inv_anti₀ (pow_pos (pow_pos w404670 _) _) ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ w857782 hk
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, rfl, hee, rfl, rfl, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨le_rfl, w665466⟩, hK.trans w437218, w491383.trans w437218, ?_, ?_, ?_, hfl, ?_, w594193⟩
    · show (sc.T ^ N) ^ cF ≤ g.β
      rw [w944431]
      exact (pow_le_pow_right₀ w857782 hcM).trans w874779
    · exact (w836951 w195375 w857782 hN1 hcM).trans hlo
    · exact (w836951 w195375 w857782 hN1 hcM).trans hΛ
    · show sc.ω.v820467 ⌊sc.lo⌋₊ ((sc.T ^ N) ^ cF)⁻¹
      rw [w944431, ← pow_one (sc.T ^ (N * cF))]
      exact w924517 1 (by rw [mul_one]; exact hcM)
  ·
    show sc.Y ^ sc.n * (g.β * sc.T ^ N) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2)
    have hx0 : 0 ≤ (g.β * sc.T ^ N) ^ cF := by positivity
    have w501123 : ((g.β * sc.T ^ N) ^ cF) ^ 4 ≤ sc.Y := by
      rw [← pow_mul]
      exact (w836951 w195375 w857782 hN1 w148024).trans w797787
    have hxn : ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp (sc.T / 2) := by
      have h1 : (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4 ≤ Real.exp (sc.T / 2) ^ 4 := by
        calc (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4
            = (((g.β * sc.T ^ N) ^ cF) ^ 4) ^ (sc.n + 1) := by ring
          _ ≤ sc.Y ^ (sc.n + 1) := pow_le_pow_left₀ (by positivity) w501123 _
          _ ≤ sc.Y ^ (sc.n * 2) := pow_le_pow_right₀ w722820 (by have := sc.w098468; omega)
          _ = (sc.Y ^ sc.n) ^ 2 := pow_mul _ _ _
          _ ≤ Real.exp sc.T ^ 2 := pow_le_pow_left₀ (by positivity) w515559 2
          _ = Real.exp (sc.T / 2) ^ 4 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp h1
    rw [pow_mul]
    calc sc.Y ^ sc.n * ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
          mul_le_mul w515559 hxn (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
  ·
    have w117257 : g.β ^ 2 ≤ Real.exp sc.T := by
      calc g.β ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) w857782) 2
        _ ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ w320978 w009678
        _ ≤ Real.exp sc.T := w797787.trans w356727
    have w152810 := w361700 (by linarith) w117257
    have h4 : (4 : ℝ) ≤ Real.exp (sc.T / 2) := by
      have := Real.add_one_le_exp (sc.T / 2); linarith [sc.w487912]
    have w076856 : 0 ≤ Real.exp (sc.T / 2) := (Real.exp_pos _).le
    calc 4 * g.β * Real.exp (sc.T / 2)
        ≤ Real.exp (sc.T / 2) * Real.exp (sc.T / 2) * Real.exp (sc.T / 2) :=
          mul_le_mul (mul_le_mul h4 w152810 (by linarith) w076856) le_rfl w076856 (mul_nonneg w076856 w076856)
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  ·
    intro a Q₂ _ hst w730263 hle w328297 w109546
    have hW : w386538 cH sc' g (sc.T ^ (N * cF)) := by
      refine ⟨hK.trans w070093, w491383.trans w070093, ?_, ?_, ?_, hfl, ?_, w594193⟩
      · rw [← pow_mul]
        exact (pow_le_pow_right₀ w857782 w702812).trans w874779
      · exact (w836951 w195375 w857782 hM1 w702812).trans hlo
      · exact (w836951 w195375 w857782 hM1 w702812).trans hΛ
      · exact w924517 cH w702812
    have w357647 : (g.β * sc.T ^ (N * cF)) ^ cH ≤ sc'.G :=
      (w836951 w195375 w857782 hM1 w702812).trans w568790
    have w157987 : sc'.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
      show sc.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹
      have w939379 : 0 ≤ sc.e / sc.T := div_nonneg sc.w126749.le w404670.le
      have w462221 : sc.e / sc.T ≤ sc.e := div_le_self sc.w126749.le w857782
      have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w404670]; exact w857782)
      calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
        _ ≤ sc.e / sc.T := pow_le_of_le_one w939379 (w462221.trans he1) (by norm_num)
        _ ≤ sc.e := w462221
        _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
        _ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
            rw [← pow_mul]
            exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 w702812)
    have w046396 : sc'.Y ^ sc'.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂ := by
      show sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂
      have hx2 : ((g.β * sc.T ^ (N * cF)) ^ cH) ^ 2 ≤ Real.exp sc.T := by
        rw [← pow_mul]
        exact (w836951 w195375 w857782 hM1 w043231).trans (w797787.trans w356727)
      have hx := w361700 (by positivity) hx2
      calc sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
            mul_le_mul w515559 hx (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Q₂ := w328297
    have hQ : (Q₂ : ℝ) ≤ Real.exp sc'.T := by
      show (Q₂ : ℝ) ≤ Real.exp (sc.T ^ N)
      refine w109546.trans (Real.exp_le_exp.mpr ?_)
      calc 2 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.w487912]
        _ ≤ sc.T ^ N := pow_le_pow_right₀ w857782 hN
    have w414016 : sc'.T ≤ sc.T ^ (N * cF) := by
      show sc.T ^ N ≤ sc.T ^ (N * cF)
      exact pow_le_pow_right₀ w857782 hNM
    have hinv : (sc.T ^ (N * cF))⁻¹ ≤ sc'.e := by
      show (sc.T ^ (N * cF))⁻¹ ≤ ((sc.T ^ N) ^ cF)⁻¹
      rw [w944431]
    exact hH w sc' g (sc.T ^ (N * cF)) w414016 hinv hW w357647 w157987 w665466 a Q₂ hst w730263 hle w046396 hQ

end w920300.v476208.w855291
