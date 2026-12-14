module

public import P.M30363
public import P.M50667
public import P.M99978
public import P.M35945
public import P.M64099
public import P.M06171
public import P.M27915
public import P.M90937
public import P.M32764
public import P.M45707

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem v478720.w184098 (D : v478720 sh) (hq : w285283 sh) (w800729 : w883580.w909312 sh)
    (h0 : ∑ σ : G, D.v384309 0 σ = 0) (γ : ℝ) : w959766 (D.v384309 γ) := by
  by_contra hγ
  obtain ⟨ψ, hψ, κ, hκ, w873598, T1, hT⟩ := D.w423961 h0 hγ
  obtain ⟨C0, w819175, w662966⟩ := w789340 hq w800729 γ ψ hψ
  obtain ⟨w145145, w906346⟩ := w668633 (G := G)
  have hA : 0 ≤ D.w502354 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  obtain ⟨w873201, w401770, w974948⟩ := w893701 hκ D.w502354 w873598 hA
  have w591162 : 0 < 1 + |γ| := by positivity
  obtain ⟨e2, w441559, w885757⟩ :=
    D.w395792 (w873201 / (4 * (C0 * (1 + |γ|)) ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (1 / e2))
  have w834335 : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have w155656 : (0 : ℝ) < m := by linarith
  have w220255 : 4 ≤ m := by exact_mod_cast w834335.le
  have w637505 : 1 / (m : ℝ) ≤ e2 := by
    have h1 : 1 / e2 < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ w441559] at h1
    rw [div_le_iff₀ w155656]
    linarith
  obtain ⟨e1, he1, w453760⟩ := D.w395792 (w873201 / (4 * (C0 * m) ^ 2)) (by positivity)
  have w869705 : 0 < min e1 (1 / (4 * (m : ℝ))) := lt_min he1 (by positivity)
  obtain ⟨K0, A', C1, hK⟩ := w662966 m (min e1 (1 / (4 * (m : ℝ)))) w220255 w869705 (min_le_right _ _)
  obtain ⟨w686899, w222260⟩ := w760272 w800729 K0
  obtain ⟨ε, hε, w222114, δ, hδ, w744651, w463705, hfin⟩ :=
    w783792 hκ w873598 A' C1 ((|w686899| + 1 / (2 * Real.pi) * |w145145|) * C0)
  obtain ⟨T, w414016, F, w047994, w260135, w261015, hF0, w392273, w554030, hPi, hP1, hP2, w540136⟩ :=
    hK ε δ (max w744651 T1) hε w222114 hδ
  have w404670 : w744651 ≤ T := le_trans (le_max_left _ _) w414016
  have w857782 : T1 ≤ T := le_trans (le_max_right _ _) w414016
  obtain ⟨w132607, w619423⟩ := hfin T w404670
  have w735590 : 0 < T := by linarith
  have w242323 : 2 * ε * T ≤ T := by
    have h2 : 2 * ε ≤ 1 := by linarith
    calc 2 * ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right h2 w735590.le
      _ = T := one_mul T
  obtain ⟨hint, ⟨δ0, w522544, w019127⟩, w796781⟩ := hT T (2 * ε * T) w857782 w132607 w242323
  set u0 := 2 * ε * T with hu0
  set w139207 := w089582 u0 T with w536209
  have w354103 : 0 ≤ w139207 := by
    rw [w536209]
    unfold w089582
    have : 0 ≤ T / u0 := div_nonneg w735590.le (by linarith)
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set w620971 := w917169 T (w334233 F) * v296260 T (w334233 F) / Fintype.card G with w354899
  have w164701 : 0 < min (min δ0 (1 / 4)) (1 / (T * (|w620971| + 1))) :=
    lt_min (lt_min w522544 (by norm_num)) (by positivity)
  set δ' := min (min δ0 (1 / 4)) (1 / (T * (|w620971| + 1))) with w975505
  have w604623 : δ' ≤ δ0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have w432337 : δ' ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have w059560 : δ' ≤ 1 := by linarith
  have w017228 : δ' * T * |w620971| ≤ 1 := by
    have h1 : δ' ≤ 1 / (T * (|w620971| + 1)) := min_le_right _ _
    have h2 : δ' * (T * (|w620971| + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ δ' * T := by positivity
    nlinarith [abs_nonneg w620971]
  have hE := D.w809984 w800729 w735590 w164701 w432337 w261015
  have w895930 := w222260 T δ' F w735590 w164701.le w261015 hF0
  have w160648 := w906346 T δ' F w735590 w164701 w432337 w261015
  have w208019 := w723341 w735590.le w164701.le w261015 hF0
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have w003935 : Real.exp (-(δ' * T)) * w620971 ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ') * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ') * u)) / Fintype.card G := by
    rw [w354899, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right w208019 hG.le
  have w354342 := w509761 (x := δ' * T) (r := w620971) (by positivity) w017228
  have w412766 : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 :=
    Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg w735590.le fun u _ => sq_nonneg _
  have hM1 : 0 ≤ C0 * m * w139207 := by positivity
  have w962385 := w453760 (min e1 (1 / (4 * (m : ℝ)))) (C0 * m * w139207) T δ' w047994 w869705 (min_le_left _ _)
    hM1 w164701 w059560 (fun τ t => hP1 τ t)
  have hM2 : 0 ≤ C0 * (1 + |γ|) * w139207 := by positivity
  have w438151 := w885757 (1 / (m : ℝ)) (C0 * (1 + |γ|) * w139207) T δ' w260135 (by positivity) w637505 hM2
    w164701 w059560 (fun τ t => ⟨by rw [mul_one_div]; exact (hP2 τ t).1, (hP2 τ t).2⟩)
  have w094685 : w873201 / (4 * (C0 * m) ^ 2) * (C0 * m * w139207) ^ 2 = w873201 / 4 * w139207 ^ 2 := by
    field_simp
  have w423175 : w873201 / (4 * (C0 * (1 + |γ|)) ^ 2) * (C0 * (1 + |γ|) * w139207) ^ 2 = w873201 / 4 * w139207 ^ 2 := by
    field_simp
  rw [w094685] at w962385
  rw [w423175] at w438151
  have w323015 : D.w172219 T δ' (w047994 + w260135) ≤
      2 * ENNReal.ofReal (w873201 / 4 * w139207 ^ 2) + 2 * ENNReal.ofReal (w873201 / 4 * w139207 ^ 2) :=
    le_trans (D.w454395 (fun τ => (hPi τ).1) (fun τ => (hPi τ).2)) (by gcongr)
  have w483802 := w796781 δ' w164701 w059560
  have w167635 := w974948 w139207 _ _ w483802 w323015
  have hne1 : D.w172219 T δ' (target γ ψ u0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top w483802
  have hne2 : D.w172219 T δ' (w047994 + w260135) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) w323015
  have w839783 : F = target γ ψ u0 T + (w047994 + w260135) := by
    funext τ u
    simp only [Pi.add_apply]
    rw [w554030 τ u]
    ring
  have w321029 := D.w689551 (P := w047994 + w260135) w164701 hint (fun τ => (hPi τ).1.add (hPi τ).2) hne1 hne2
  rw [← w839783] at w321029
  have w609424 : D.w874905 T δ' F ≤ -(κ * w139207 ^ 2) + w873598 * (w139207 + u0) + κ / 4 * w139207 ^ 2 := by
    have h1 := (abs_le.mp w321029).2
    have h2 := w019127 δ' w164701 w604623
    linarith
  have w409795 : 0 < 1 / (2 * Real.pi) := by positivity
  have hA1 := mul_le_mul_of_nonneg_left w160648 w409795.le
  have hA2 := mul_le_mul_of_nonneg_left w609424 w409795.le
  have hS : w686899 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
      1 / (2 * Real.pi) * (w145145 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
      (|w686899| + 1 / (2 * Real.pi) * |w145145|) * C0 * u0 := by
    have e1 : w686899 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |w686899| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) w412766)
        (mul_le_mul_of_nonneg_left w392273 (abs_nonneg _))
    have e2 : w145145 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |w145145| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) w412766)
        (mul_le_mul_of_nonneg_left w392273 (abs_nonneg _))
    have w694113 := mul_le_mul_of_nonneg_left e2 w409795.le
    linarith
  have s1 : w620971 - 1 + 1 / (2 * Real.pi) * -(w145145 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) -
      1 / (2 * Real.pi) * (-(κ * w139207 ^ 2) + w873598 * (w139207 + u0) + κ / 4 * w139207 ^ 2) ≤
      w229162 sh 0 T δ' (w334233 F) := by
    rw [hE]
    linarith [w003935, w354342, hA1, hA2]
  have s2 : 1 / (2 * Real.pi) * (3 / 4 * κ) * w139207 ^ 2 ≤ 1 + 1 / (2 * Real.pi) * w873598 * (w139207 + u0) +
      (w417772 sh K0 T (w334233 F) - w620971) +
      (w686899 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
        1 / (2 * Real.pi) * (w145145 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
    linarith [s1, w895930]
  linarith [s2, w540136, hS, w619423]

end w920300
