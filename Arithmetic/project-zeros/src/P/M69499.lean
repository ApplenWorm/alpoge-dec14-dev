module

public import P.M09698
public import P.M03709
public import P.M99889
public import P.M51800
public import P.M34272
public import P.M71475
public import P.M14048
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w149242

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w493327 {x w223642 q : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : w223642 * x ^ b ≤ q) : w223642 * x ^ a ≤ q := by
  rcases le_total 0 w223642 with hR | hR
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) hR) h
  · have := pow_nonneg (zero_le_one.trans hx) a
    nlinarith

theorem w329723 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem w439081 {Θ T : ℝ} {c : ℕ} (hΘ : 100 ≤ Θ) (hc : 10000 ≤ c) (hT : Θ ^ c ≤ T) :
    Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : (Θ ^ 5) ^ (2000 : ℕ) ≤ T := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w650868 (by omega)) hT
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
  convert h2 using 2; norm_num

theorem w653842 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ w650868 (show 1 ≤ 4 by norm_num)
  have h2 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ w650868 (by norm_num)
  have h3 : Θ ^ 3 ≤ Θ ^ 4 := pow_le_pow_right₀ w650868 (by norm_num)
  have h4 : 4 * Θ ^ 4 ≤ Θ ^ 5 := by
    have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
    rw [e]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 4]
  have e : Θ * (Θ + 1) * (1 + Θ ^ 2) = Θ ^ 4 + Θ ^ 3 + Θ ^ 2 + Θ := by ring
  rw [e]; linarith

theorem w956413 (v : v617641) : (w364621 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [w364621]

theorem w930015 (sc : w816080) (hT : (2 : ℝ) ^ 243 ≤ sc.T) :
    20 * w648824.v670591 sc 2 ≤ w648824.v670591 sc 5 ∧ 100 / sc.T ≤ w648824.v670591 sc 5 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T ^ ((1 : ℝ) / 243) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.rpow_nonneg w404670.le _
  have w254762 : x ^ 243 = sc.T := by
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 243, ← Real.rpow_mul w404670.le]; norm_num
  have hx2 : 2 ≤ x := by
    rcases lt_or_ge x 2 with hlt | h2
    · have h := pow_lt_pow_left₀ hlt hx0 (by norm_num : (243 : ℕ) ≠ 0)
      rw [w254762] at h; linarith
    · exact h2
  have w961844 : 0 < x := by linarith
  have w574061 : w648824.v670591 sc 5 = x⁻¹ := by
    unfold w648824.v670591
    rw [hx, ← Real.rpow_neg_one, ← Real.rpow_mul w404670.le]; congr 1; norm_num
  have e2 : w648824.v670591 sc 2 = (x ^ 27)⁻¹ := by
    unfold w648824.v670591
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 27, ← Real.rpow_mul w404670.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul w404670.le]; congr 1; norm_num
  constructor
  · rw [w574061, e2, ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) w961844]
    have w492433 : (2 : ℝ) ^ 26 ≤ x ^ 26 := pow_le_pow_left₀ (by norm_num) hx2 26
    have e : x ^ 27 = x * x ^ 26 := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left w492433 hx0]
  · rw [w574061, ← w254762, div_le_iff₀ (by positivity)]
    have e : x ^ 243 = x * x ^ 242 := by ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ w961844.ne', one_mul]
    have w793236 : (2 : ℝ) ^ 242 ≤ x ^ 242 := pow_le_pow_left₀ (by norm_num) hx2 242
    have w715732 : (100 : ℝ) ≤ 2 ^ 242 := by norm_num
    linarith

theorem w447613 {ϖ T G : ℝ} (hϖ : 1 ≤ ϖ) (hT : 1 ≤ T) (hG : 10 * ϖ * T ≤ G) :
    ∃ R' : ℕ, ϖ * G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ G ^ 4 := by
  refine ⟨⌈ϖ * G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have w845218 : (0 : ℝ) ≤ 10 * ϖ := by linarith
  have w833019 : 10 * ϖ ≤ G := by
    have := mul_le_mul_of_nonneg_left hT w845218
    linarith
  have w736210 : (10 : ℝ) ≤ G := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ϖ * G ^ 2 by positivity)
  have a1 : 10 * (ϖ * G ^ 2) ≤ G ^ 3 :=
    calc 10 * (ϖ * G ^ 2) = (10 * ϖ) * G ^ 2 := by ring
      _ ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right w833019 (sq_nonneg G)
      _ = G ^ 3 := by ring
  have a2 : (1000 : ℝ) ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) w736210 3
    norm_num at this
    linarith
  have a3 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

end w920300.Filter.w149242

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter.w149242

set_option maxHeartbeats 800000 in
theorem w810851 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : w816080) (g' : w566519), w579524 c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, w518834 ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, w223642 * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
    ∀ J : ∀ i, w.w514595 sc' (2 ^ k i) (w883580.Cone.w398937 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
      Le (w345773 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α : w536022 κ m => (J α.2).tow223076.tow889322))
        (w954675 (w := w) 𝓔 N ϖ R) (20 * w648824.v670591 sc' 5) := by
  obtain ⟨ch, hh⟩ := w391926
  obtain ⟨cs, hs⟩ := w000674.w999336
  obtain ⟨_, cn, hn⟩ := w916451 hH
  refine ⟨8, ch + cs + cn + 10300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 w712974 𝓔 hinj w223642 w279686 w594416 R hR1 _ sc' g' w745764 _ w414016 _ hβ' _ _ k hF w835022
    w942730 _ J
  generalize hc : ch + cs + cn + 10300 = c at *
  have hΘ : (100 : ℝ) ≤ Θ := w712974.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w671688 : Θ ^ c ≤ sc.T := w712974.w241964
  have w517208 : Θ ^ c ≤ sc'.T := by rw [w414016]; exact w671688
  have w874779 : sc.T ^ c ≤ g.β := hE.w654594.2.2.2.1
  have w354342 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138.le; positivity)
  have w263270 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [w712974.w631386]
    have := mul_le_mul_of_nonneg_left w354342 (by linarith [g.w751549] : (0 : ℝ) ≤ 2 / 5 * g.β)
    linarith
  have w944431 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w845218 : 0 < (ϖ : ℝ) := by linarith [g.w751549]
  have w678375 : (0 : ℝ≥0) < ϖ := by exact_mod_cast w845218
  have w428888 : sc.T ≤ ϖ := by
    have w715732 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.w487912]
    linarith
  have w567595 : sc'.T ≤ ϖ := by rw [w414016]; exact w428888
  have w783926 : (1 : ℝ) ≤ sc'.T := by rw [w414016]; exact w857782
  have hm1 : 1 ≤ m := w712974.w562341
  have w394628 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast w712974.w340158) w712974.r_le
  have w263410 : (κ : ℝ) ≤ Θ := w712974.w823281
  have w783453 : (1 : ℝ) ≤ ϖ := le_trans w857782 w428888
  have w720758 : 1 ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul w783453 w783926 zero_le_one (by linarith)
    linarith
  have w629849 : (ϖ : ℝ) ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul_of_nonneg_left w783926 w845218.le
    linarith
  have w757490 : ∀ i, Real.log (((2 ^ k i : ℕ)) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i; rw [w414016]; push_cast; exact w835022 i
  have hQR : ∀ i, w223642 * (g'.β * sc'.T) ^ c ≤ (((2 ^ k i : ℕ)) : ℝ) := by
    intro i; push_cast; exact w942730 i
  have w649543 : ∀ i : Fin 3, Le (w345773 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) (1 : ℤ))
      (w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) J (w071925 i)))
      (w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N))) (4 * w648824.v670591 sc' 5) := by
    intro i
    have w925635 : w071925 i = some (-1) ∨ w071925 i = some (-2) ∨ w071925 i = none := by
      fin_cases i <;> simp [w071925]
    have w463900 : (κ : ℝ) * (m + 1) * (1 + Real.log w223642) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
      have h5 := w439081 (c := c) hΘ (by omega) w517208
      have w532320 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
      have hA : (κ : ℝ) * (m + 1) * (1 + Real.log w223642) ≤ (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) w532320
      have hB : (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul w263410 (by linarith) (by positivity) (by linarith)
      linarith [w653842 hΘ]
    have hb : |((1 : ℤ) : ℝ)| * w223642 * (g'.β * sc'.T) ^ ch ≤ (((2 ^ k (Fin.last m) : ℕ)) : ℝ) := by
      rw [Int.cast_one, abs_one, one_mul]
      exact w493327 w720758 (Nat.cast_nonneg _) (by omega) (hQR _)
    have h := hh w sc' g' (w745764.mono (by omega)) 𝓔 w223642 w279686 w463900 (fun i => 2 ^ k i)
      (hF.mono (pow_le_pow_right₀ w720758 (by omega))) w757490 1 hb sc'.n
      (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))) J (w071925 i) w925635
    exact v477383.w879698 (v477383.w196144 h (w364621 (w071925 i)))
      (mul_le_mul_of_nonneg_right (w956413 _) (w354834 sc' 5))
  have w417284 : g'.β * sc'.T ≤ sc'.G := le_trans (le_self_pow₀ w720758 (by omega)) w745764.w641148
  rw [hβ'] at w417284
  obtain ⟨R', w313588, w062886⟩ := w447613 w783453 w783926 w417284
  have w448493 : ∀ i : Fin 3, v477383.w790130 (w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) J (w071925 i)))
      (R' / ϖ) (w648824.v670591 sc' 2) := fun i =>
    hs w sc' g' (w745764.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ w650868 (by omega)) w517208) κ m hm1 w394628 w263410
      ϖ R' w567595 w313588 (fun i => 2 ^ k i) _ J (w071925 i)
  have hyR : ∀ i : Fin 3, v477383.w790130 (w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N)))
      (R / ϖ) (w648824.v670591 sc' 2) := fun i =>
    w098372.w035717 (c := c) (by omega) w712974 hinj w279686 w594416 hR1 w845218 w414016 (w071925 i)
  have w459568 := v477383.w322387 w999859 w329723 (by norm_num) w678375 w649543 w448493 hyR
  have h3 := v477383.w196144 w459568 3
  have w752278 := hn w sc' g' (w745764.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ w650868 (by omega)) w517208)
    κ m hm1 w394628 w263410 ϖ R' w567595 w629849 w313588 w062886 (fun i => 2 ^ k i)
    (hF.mono (pow_le_pow_right₀ w720758 (by omega))) w757490 (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η)))
    measurableSet_Ioc (by rw [hβ']; exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) J
  have w631808 : ((5 * m : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) := by push_cast; ring
  rw [w631808] at w752278
  have hfin := v477383.w257263 h3 w752278
  refine v477383.w879698 hfin ?_
  have w524611 : (2 : ℝ) ^ 243 ≤ sc'.T :=
    calc (2 : ℝ) ^ 243 ≤ Θ ^ 243 := pow_le_pow_left₀ (by norm_num) (by linarith) 243
      _ ≤ Θ ^ c := pow_le_pow_right₀ w650868 (by omega)
      _ ≤ sc'.T := w517208
  obtain ⟨a, b⟩ := w930015 sc' w524611
  have w539427 := w345579 sc' 4
  have w715732 : 100 / (ϖ : ℝ) ≤ 100 / sc'.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) w567595
  push_cast
  linarith

end w920300.Filter
