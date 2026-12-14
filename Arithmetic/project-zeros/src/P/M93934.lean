module
public import P.M09698
public import P.M52190
public import P.M12812
public import P.M15707
public import P.M69891
public import P.M00035
public import P.M62055

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w006428 (hH : w416668) (hR : w327258) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w111917 c sc g → 2 * (1 - 3 / sc.T) ≤ Real.exp (g.K * g.η) →
    Real.exp (g.K * g.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : ℕ, sc.n ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ (2 : ℝ) ^ k →
      (2 : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.w514595 sc (2 ^ k)
        (w883580.Cone.w398937 sc.n fun μ => ∑ i ∈ Finset.range g.K, (g.w158275 i).indicator 1 μ))
      (B : w131897 → ZMod (2 ^ k)), w369767 B →
      dist (w831599 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (J.Y B ⊞₂ (sc.T ^ 2).toNNReal • w851296 w.A.tow058570 fun o => (B o).val / 2 ^ sc.n))
        (w851296 w.A.tow058570 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ C * sc.n / sc.T := by
  obtain ⟨cF, hF⟩ := w883580.v169393 hH hR
  refine ⟨400, max cF 6, ?_⟩
  intro w sc g w080981 h3 h1 k hk w800715 w974735 J B hB
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w214323 : w111917 6 sc g := w111917.mono (le_max_right _ _) w080981
  have w920821 : w111917 cF sc g := w111917.mono (le_max_left _ _) w080981
  have he0 : 0 < sc.e := sc.w126749
  have w439291 : sc.e ≤ (sc.T ^ 6)⁻¹ := w214323.1.1
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  set W := w.A.tow058570 with hW
  let q₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have w957186 : ((q₀ : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
  have w991805 : sc.T ^ 6 ≤ g.β := w214323.2.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := by
    have w860464 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have w597482 : 0 ≤ sc.Y := by linarith [sc.w581903]
  have w918428 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k := by
    rw [w957186]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904
      (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg w597482 _)) w800715
  have w532384 := w243186.w108370 g sc.n
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = ((w243186.w309839 g sc.n).trunc (w243186.w309839 g sc.n).n).w321324 →
      ∀ J' : w.w514595 sc ((q₀ : ℕ) ^ k) a,
        w530770 (J'.Y B) (w851296 W fun o => (B o).val / (q₀ : ℕ) ^ sc.n) ≤ 1 / sc.T := by
    intro a ha J'
    subst ha
    exact hF w sc g w920821 q₀ (by rw [w957186]; linarith) g.K (w243186.w309839 g sc.n)
      (w243186.w007884 g sc.n) (by rw [w957186]; exact h1) k sc.n (w243186.w007884 g sc.n) hk
      w918428 (by rw [w957186]; exact w974735) J' B hB
  have w346592 : w530770 (J.Y B) (w851296 W fun o => (B o).val / 2 ^ sc.n) ≤ 1 / sc.T :=
    key (w243186.w566981 g sc.n) w532384.symm J
  have hu := w586047.w263571 hk hB
  have w982678 := w586047.w632034 W hk B
  have hF0 := w883580.w817073 W hk B
  have hρ : 0 < (sc.T ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
  have w702938 := w259374.w987007 (W := W) hu (J.Y B) hρ
  rw [w982678, Real.coe_toNNReal _ (by positivity)] at w702938
  rw [hF0]
  refine w702938.trans ?_
  rw [← hF0]
  have hA := (w250976.1 hu).1
  have w279836 : w225675 (w851296 W fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 = sc.n * Real.log 2 := by
    rw [w761826 hA.1, hA.H, ZMod.card, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hg2 := w178017.w514595.w099495 w J hB
  have hip := w178017.w514595.w535850 w J hB
  have e1 := w243186.w341441 g sc.n
  have e2 := w243186.w643833 g sc.n
  erw [e1] at hg2
  erw [e2] at hip
  set M := (g.K : ℝ) * g.η with hM
  have w646646 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) g.w890138.le
  have w518073 : M ≤ Real.log 2 := by
    have h2 : Real.exp M ≤ 2 := le_trans h1 (by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith)
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos _) h2
  have w116257 : Real.log 2 - 6 / sc.T ≤ M := by
    have hx0 : 0 < 1 - 3 / sc.T := by
      have : 3 / sc.T ≤ 3 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) w879478
      linarith
    have hl := Real.log_le_log (by positivity) h3
    rw [Real.log_exp, Real.log_mul (by norm_num) hx0.ne'] at hl
    have hb := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : (1 - 3 / sc.T)⁻¹ = sc.T / (sc.T - 3) := by
      field_simp
    have hq : sc.T / (sc.T - 3) - 1 ≤ 6 / sc.T := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) w404670]
      nlinarith
    rw [hinv] at hb
    linarith
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set u := 1 / sc.T with hu'
  have hu0 : 0 ≤ u := by positivity
  have hE : sc.e * sc.T ≤ u := by
    have w240912 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
    have w911673 : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right w439291 (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [hu', le_div_iff₀ w404670]
    nlinarith
  have w247376 : u ≤ sc.n * u := le_mul_of_one_le_left hu0 hn1
  have w578897 : (sc.n : ℝ) * (Real.log 2 - M) ≤ sc.n * (6 * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have w399657 : 6 / sc.T = 6 * u := by rw [hu']; ring
    linarith [w116257, w399657]
  set g2 := w225675 (J.Y B) ^ 2 with w819829
  have w099079 : g2 ≤ sc.n * M + 100 * (sc.e * sc.T) := by linarith [(abs_le.1 hg2).2]
  have w477409 : sc.n * M - 100 * (sc.e * sc.T) ≤ w530770 (J.Y B) (w851296 W B) := by linarith [(abs_le.1 hip).1]
  have w377406 : 0 ≤ g2 := by positivity
  have w193985 : g2 ≤ sc.n + 1 := by
    have : (sc.n : ℝ) * M ≤ sc.n := mul_le_of_le_one_right (by positivity) (w518073.trans w203211)
    have : 100 * (sc.e * sc.T) ≤ 1 := by
      have : u ≤ 1 / 100 := by rw [hu']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) w879478
      linarith
    linarith
  have w157548 : g2 / sc.T ^ 2 ≤ sc.n * u + u := by
    rw [show (sc.n : ℝ) * u + u = (sc.n + 1) / sc.T by rw [hu']; ring, div_le_div_iff₀ (by positivity) w404670]
    have w414016 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc g2 * sc.T ≤ (sc.n + 1) * sc.T := mul_le_mul_of_nonneg_right w193985 w404670.le
      _ ≤ (sc.n + 1) * sc.T ^ 2 := mul_le_mul_of_nonneg_left w414016 (by positivity)
  rw [w279836]
  have hgoal : ((400 : ℕ) : ℝ) * sc.n / sc.T = 400 * (sc.n * u) := by rw [hu']; push_cast; ring
  rw [hgoal]
  linarith [w346592, w157548, w099079, w477409, w578897, hE, w247376]

end w920300.Filter
