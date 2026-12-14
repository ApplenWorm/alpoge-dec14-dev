import P.M61363
import P.M19857
import P.M74788
import P.M61621
import P.M38658
import P.M46288

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194

open w438592.w564264

variable {n : ℕ}

private theorem w466171 {y δ N M K : ℝ} {a k L e c : ℕ} (hδ : 0 < δ)
    (hN : 2 ≤ N) (w692944 : δ ≤ N ^ e) (hM : 1 ≤ M) (hMN : M ≤ N) (hK : 0 < K) (hKc : K ^ 2 ≤ 2 ^ c)
    (ha : 2 * k + 2 * L + e + c + 1 ≤ a) (h : y ^ 2 < (δ / N ^ a) ^ a) : y * (K * M ^ L) < δ ^ k := by
  have hN1 : 1 ≤ N := by linarith
  have w595136 : 0 < N := by linarith
  have w865852 : δ ^ a ≤ δ ^ (2 * k) * N ^ (e * a) := by
    have hsplit : δ ^ a = δ ^ (2 * k) * δ ^ (a - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ ^ (a - 2 * k) ≤ (N ^ e) ^ (a - 2 * k) := pow_le_pow_left₀ hδ.le w692944 _
      _ = N ^ (e * (a - 2 * k)) := by rw [pow_mul]
      _ ≤ N ^ (e * a) := pow_le_pow_right₀ hN1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have w354342 : e * a + (c + 2 * L) ≤ a * a := by nlinarith
  have hKM : (K * M ^ L) ^ 2 ≤ N ^ (c + 2 * L) := by
    rw [mul_pow, ← pow_mul, pow_add]
    refine mul_le_mul (hKc.trans (pow_le_pow_left₀ (by norm_num) hN c)) ?_ (by positivity) (by positivity)
    calc M ^ (L * 2) ≤ N ^ (L * 2) := pow_le_pow_left₀ (by linarith) hMN _
      _ = N ^ (2 * L) := by rw [mul_comm]
  have w138665 : 0 < (K * M ^ L) ^ 2 := by positivity
  have w328243 : (δ / N ^ a) ^ a = δ ^ a / N ^ (a * a) := by rw [div_pow, ← pow_mul]
  have hsq : (y * (K * M ^ L)) ^ 2 < (δ ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    calc y ^ 2 * (K * M ^ L) ^ 2 < δ ^ a / N ^ (a * a) * (K * M ^ L) ^ 2 := by
          rw [← w328243]; exact mul_lt_mul_of_pos_right h w138665
      _ ≤ δ ^ a / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ ≤ δ ^ (2 * k) * N ^ (e * a) / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ = δ ^ (2 * k) * (N ^ (e * a + (c + 2 * L)) / N ^ (a * a)) := by rw [pow_add]; ring
      _ ≤ δ ^ (2 * k) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ hN1 w354342
      _ = δ ^ (2 * k) := mul_one _
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private def v034543 (K : ℝ) (L : ℕ) (Z : v748001 n) (ξ : v506607 n) : ℝ :=
  ‖MvPolynomial.eval ξ Z.w739387‖ / (K * (1 + ‖ξ‖) ^ L)

private def v604456 (K : ℝ) (L : ℕ) (Z : v748001 n) : Prop :=
  ∀ (ξ : v506607 n) (t t' : ℂ), MvPolynomial.eval ξ Z.w739387 ≠ 0 → w021680 Z.eqn (ξ, t) = 0 →
    w021680 Z.eqn (ξ, t') = 0 → t ≠ t' → ‖MvPolynomial.eval ξ Z.w739387‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖

open Classical in
private def w865944 (K : ℝ) (L : ℕ) (Z : v748001 n) (q : v506607 (n + 1)) : ℂ :=
  if h : ∃ t, w021680 Z.eqn (Fin.tail q, t) = 0 ∧ ‖q 0 - t‖ < v034543 K L Z (Fin.tail q) / 2 then
    h.choose else 0

private def w382516 (κ : ℝ) (A : ℕ) (Z : v748001 n) (q : v506607 (n + 1)) : v506607 (n + 1) := fun j =>
  (κ : ℂ) * w021680 Z.eqn (Fin.tail q, q 0) * Function.update q 0 1 j ^ A /
    MvPolynomial.eval (Fin.tail q) Z.w739387 ^ Z.eqn.natDegree

private theorem w644477 {K : ℝ} {L : ℕ} {Z : v748001 n} (hK : 0 < K) (hsep : v604456 K L Z)
    {ξ : v506607 n} {t t' : ℂ} (hΔ : MvPolynomial.eval ξ Z.w739387 ≠ 0) (ht : w021680 Z.eqn (ξ, t) = 0)
    (ht' : w021680 Z.eqn (ξ, t') = 0) (hlt : ‖t - t'‖ < v034543 K L Z ξ) : t = t' := by
  by_contra w713276
  have h1 := hsep ξ t t' hΔ ht ht' w713276
  have hpos : 0 < K * (1 + ‖ξ‖) ^ L := by positivity
  rw [v034543, lt_div_iff₀ hpos] at hlt
  nlinarith

private theorem w376663 {K : ℝ} {L : ℕ} {Z : v748001 n} (hK : 0 < K) (hsep : v604456 K L Z)
    {q : v506607 (n + 1)} {t : ℂ} (hΔ : MvPolynomial.eval (Fin.tail q) Z.w739387 ≠ 0)
    (ht : w021680 Z.eqn (Fin.tail q, t) = 0) (hq : ‖q 0 - t‖ < v034543 K L Z (Fin.tail q) / 2) :
    w865944 K L Z q = t := by
  unfold w865944
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    refine w644477 hK hsep hΔ h1 ht ?_
    calc ‖hex.choose - t‖ = ‖(q 0 - t) - (q 0 - hex.choose)‖ := by congr 1; ring
      _ ≤ ‖q 0 - t‖ + ‖q 0 - hex.choose‖ := norm_sub_le _ _
      _ < _ := by linarith
  · exact absurd ⟨t, ht, hq⟩ hex

private theorem w130403 (κ : ℝ) (A : ℕ) (Z : v748001 n) {q : v506607 (n + 1)}
    (hq : MvPolynomial.eval (Fin.tail q) Z.w739387 ≠ 0) : AnalyticAt ℂ (w382516 κ A Z) q := by
  rw [analyticAt_pi_iff]
  intro j
  have hw : AnalyticAt ℂ (fun q : v506607 (n + 1) => Function.update q 0 1 j) q := by
    by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; exact analyticAt_const
    · simp only [Function.update_of_ne hj]
      exact (ContinuousLinearMap.proj j : v506607 (n + 1) →L[ℂ] ℂ).analyticAt q
  exact ((analyticAt_const.mul (w949792.w810529 Z.eqn q)).mul (hw.pow A)).div
    ((w949792.w605183 Z.w739387 q).pow _) (pow_ne_zero _ hq)

private theorem w181434 {κ : ℝ} {A : ℕ} {Z : v748001 n} (hκ : 0 < κ) {q : v506607 (n + 1)}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.w739387 ≠ 0) (hq : w142498 (w382516 κ A Z q) < 1) :
    κ * ‖w021680 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A <
      2 ^ A * ‖MvPolynomial.eval (Fin.tail q) Z.w739387‖ ^ Z.eqn.natDegree := by
  set w := Function.update q 0 1 with w381514
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖) Finset.univ_nonempty
  have hw0 : ‖w 0‖ = 1 := by simp [w]
  have htail : ‖Fin.tail q‖ ≤ ‖w j‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hi : Fin.tail q i = w i.succ := by
      simp [w, Fin.tail]
    rw [hi]; exact hj _ (Finset.mem_univ _)
  have h1 : (1 : ℝ) ≤ ‖w j‖ := hw0 ▸ hj 0 (Finset.mem_univ _)
  have hM : 1 + ‖Fin.tail q‖ ≤ 2 * ‖w j‖ := by linarith
  have w504469 : ‖w382516 κ A Z q j‖ < 1 := by
    have hle : ‖w382516 κ A Z q j‖ ^ 2 ≤ w142498 (w382516 κ A Z q) :=
      Finset.single_le_sum (f := fun i => ‖w382516 κ A Z q i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (w382516 κ A Z q j)]
  have w107972 : ‖w382516 κ A Z q j‖ = κ * ‖w021680 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A /
      ‖MvPolynomial.eval (Fin.tail q) Z.w739387‖ ^ Z.eqn.natDegree := by
    simp [w382516, w, norm_pow, abs_of_pos hκ]
  rw [w107972, div_lt_one (by positivity)] at w504469
  calc κ * ‖w021680 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A
      ≤ κ * ‖w021680 Z.eqn (Fin.tail q, q 0)‖ * (2 * ‖w j‖) ^ A := by gcongr
    _ = 2 ^ A * (κ * ‖w021680 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A) := by ring
    _ < _ := mul_lt_mul_of_pos_left w504469 (by positivity)


private theorem w125109 {K w366843 : ℝ} {L w828703 : ℕ} {Z : v748001 n} (hK : 0 < K) (w505641 : 0 ≤ w366843)
    (w508389 : ∀ ξ : v506607 n, ‖MvPolynomial.eval ξ Z.w739387‖ ≤ w366843 * (1 + ‖ξ‖) ^ w828703) {ξ : v506607 n} {s : ℂ}
    (hΔ : MvPolynomial.eval ξ Z.w739387 ≠ 0)
    (hq : ((4 * K) ^ Z.eqn.natDegree + w366843 ^ Z.eqn.natDegree) * ‖w021680 Z.eqn (ξ, s)‖ *
      (1 + ‖ξ‖) ^ ((L + w828703) * Z.eqn.natDegree) < ‖MvPolynomial.eval ξ Z.w739387‖ ^ Z.eqn.natDegree) :
    ∃ t, w021680 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < 1 ∧ ‖s - t‖ < v034543 K L Z ξ / 4 := by
  set d := Z.eqn.natDegree
  set M := 1 + ‖ξ‖ with w357003
  set δ := ‖MvPolynomial.eval ξ Z.w739387‖
  set y := ‖w021680 Z.eqn (ξ, s)‖
  have hM1 : 1 ≤ M := by simp [M]
  have w931902 : 0 < M := by linarith
  have hδ : 0 < δ := norm_pos_iff.2 hΔ
  have hy : 0 ≤ y := norm_nonneg _
  have w163632 : 0 < w366843 := by
    rcases w505641.lt_or_eq with h | h
    · exact h
    · have := w508389 ξ; rw [← h, zero_mul] at this; linarith
  have w091560 : M ^ (w828703 * d) ≤ M ^ ((L + w828703) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have w860498 : M ^ (L * d) ≤ M ^ ((L + w828703) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have w313712 : y < 1 := by
    have w285423 : δ ^ d ≤ w366843 ^ d * M ^ ((L + w828703) * d) := by
      calc δ ^ d ≤ (w366843 * M ^ w828703) ^ d := pow_le_pow_left₀ hδ.le (w508389 ξ) d
        _ = w366843 ^ d * M ^ (w828703 * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := by gcongr
    have hlt : w366843 ^ d * M ^ ((L + w828703) * d) * y < w366843 ^ d * M ^ ((L + w828703) * d) * 1 := by
      have : w366843 ^ d * y * M ^ ((L + w828703) * d) ≤ ((4 * K) ^ d + w366843 ^ d) * y * M ^ ((L + w828703) * d) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have w502730 : v034543 K L Z ξ / 4 = δ / (4 * K * M ^ L) := by
    rw [v034543, ← w357003, div_div]; congr 1; ring
  have w737972 : y < (v034543 K L Z ξ / 4) ^ d := by
    rw [w502730, div_pow, lt_div_iff₀ (by positivity)]
    have : y * (4 * K * M ^ L) ^ d ≤ ((4 * K) ^ d + w366843 ^ d) * y * M ^ ((L + w828703) * d) := by
      rw [mul_pow, ← pow_mul]
      calc y * ((4 * K) ^ d * M ^ (L * d)) ≤ y * ((4 * K) ^ d * M ^ ((L + w828703) * d)) := by gcongr
        _ = (4 * K) ^ d * y * M ^ ((L + w828703) * d) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    linarith
  have w782947 : 0 < v034543 K L Z ξ / 4 := by rw [w502730]; positivity
  set ρ := min 1 (v034543 K L Z ξ / 4)
  have hρ : 0 < ρ := lt_min one_pos w782947
  have w751302 : y < ρ ^ d := by
    rcases min_choice 1 (v034543 K L Z ξ / 4) with h | h
    · rw [show ρ = 1 from h, one_pow]; exact w313712
    · rw [show ρ = v034543 K L Z ξ / 4 from h]; exact w737972
  obtain ⟨t, ht, hst⟩ := w946877.w437557 Z ξ s hρ w751302
  exact ⟨t, ht, hst.trans_le (min_le_left _ _), hst.trans_le (min_le_right _ _)⟩

private theorem w539716 {K : ℝ} {L : ℕ} {Z : v748001 n} (hK : 0 < K)
    (hsep : v604456 K L Z) {q : v506607 (n + 1)} {t : ℂ}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.w739387 ≠ 0) (ht : w021680 Z.eqn (Fin.tail q, t) = 0)
    (hq : ‖q 0 - t‖ < v034543 K L Z (Fin.tail q) / 4) : DifferentiableAt ℂ (w865944 K L Z) q := by
  obtain ⟨c, hc0, hc⟩ := w949792.w673503 Z hΔ ht
  obtain ⟨φ, hφt, w366310, w772505⟩ :=
    w302041.w181144 (w949792.w251145 Z.eqn _) hc hc0 ht
  let T : v506607 (n + 1) →L[ℂ] v506607 n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hT : ∀ q', T q' = Fin.tail q' := fun q' => rfl
  have hgd : DifferentiableAt ℂ (fun q' => φ (T q')) q := w366310.comp q T.differentiableAt
  have w039659 : ∀ᶠ q' in 𝓝 q, w021680 Z.eqn (Fin.tail q', φ (T q')) = 0 :=
    (T.continuous.tendsto q).eventually w772505
  have w156201 : Continuous fun q' : v506607 (n + 1) => MvPolynomial.eval (T q') Z.w739387 :=
    (MvPolynomial.continuous_eval Z.w739387).comp T.continuous
  have w699822 : ∀ᶠ q' in 𝓝 q, MvPolynomial.eval (T q') Z.w739387 ≠ 0 :=
    w156201.continuousAt.eventually_ne hΔ
  have w282360 : Continuous fun q' : v506607 (n + 1) => v034543 K L Z (T q') / 2 := by
    unfold v034543
    refine ((w156201.norm.div ?_ fun q' => ?_).div_const 2)
    · exact continuous_const.mul ((continuous_const.add T.continuous.norm).pow L)
    · positivity
  have w704449 : ContinuousAt (fun q' : v506607 (n + 1) => ‖q' 0 - φ (T q')‖) q :=
    ((continuous_apply 0).continuousAt.sub hgd.continuousAt).norm
  have w346004 : 0 < v034543 K L Z (Fin.tail q) := by
    unfold v034543; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  have w738015 : ∀ᶠ q' in 𝓝 q, ‖q' 0 - φ (T q')‖ < v034543 K L Z (T q') / 2 := by
    refine w704449.eventually_lt w282360.continuousAt ?_
    show ‖q 0 - φ (Fin.tail q)‖ < v034543 K L Z (Fin.tail q) / 2
    rw [hφt]; linarith
  have heq : w865944 K L Z =ᶠ[𝓝 q] fun q' => φ (T q') := by
    filter_upwards [w039659, w699822, w738015] with q' h1 h2 h3
    exact w376663 hK hsep h2 h1 h3
  exact hgd.congr_of_eventuallyEq heq


theorem w651080 : w564264 := by
  intro hL n Z
  obtain ⟨K1, L1, hK1, hsep⟩ := w946877.w194678 Z
  obtain ⟨K2, L2, hK2, w752278⟩ := w946877.w552127 Z
  obtain ⟨w366843, w828703, w505641, w508389⟩ := w438592.w829726.w868063.w648810 Z.w739387
  set d := Z.eqn.natDegree with hd
  set A := (L1 + w828703) * d with hA
  set κ : ℝ := 2 ^ A * ((4 * K1) ^ d + w366843 ^ d) with w493070
  have hκ : 0 < κ := by positivity
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt w366843 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt ((2 * K1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨w915672, hc3⟩ := pow_unbounded_of_one_lt (((n + 1 : ℝ) * κ * K2) ^ 2) (by norm_num : (1 : ℝ) < 2)
  have w036682 : ∀ q : v506607 (n + 1), MvPolynomial.eval (Fin.tail q) Z.w739387 ≠ 0 →
      w142498 (w382516 κ A Z q) < 1 → ((4 * K1) ^ d + w366843 ^ d) * ‖w021680 Z.eqn (Fin.tail q, q 0)‖ *
        (1 + ‖Fin.tail q‖) ^ ((L1 + w828703) * d) < ‖MvPolynomial.eval (Fin.tail q) Z.w739387‖ ^ d := by
    intro q h1 h2
    have h := w181434 hκ h1 h2
    have w402470 : (0 : ℝ) < 2 ^ A := by positivity
    refine lt_of_mul_lt_mul_left ?_ w402470.le
    calc 2 ^ A * (((4 * K1) ^ d + w366843 ^ d) * ‖w021680 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A)
        = κ * ‖w021680 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A := by rw [w493070]; ring
      _ < _ := h
  have w346004 : ∀ ξ : v506607 n, MvPolynomial.eval ξ Z.w739387 ≠ 0 → 0 < v034543 K1 L1 Z ξ := fun ξ hΔ => by
    unfold v034543; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  refine ⟨{q | MvPolynomial.eval (Fin.tail q) Z.w739387 ≠ 0 ∧ w142498 (w382516 κ A Z q) < 1}, w865944 K1 L1 Z,
    2 * (d + 1) + 2 * (L1 + (L2 + A)) + (c0 + w828703) + c1 + w915672 + 1, ?_, ?_, ?_, ?_⟩
  · have hT : Continuous fun q : v506607 (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply i.succ
    exact w309465.w882623 (g := fun q => MvPolynomial.eval (Fin.tail q) Z.w739387)
      hL ((MvPolynomial.continuous_eval Z.w739387).comp hT)
      (fun q _ => w949792.w605183 Z.w739387 q) (fun q hq => w130403 κ A Z hq)
  · intro q hq
    obtain ⟨t, ht, -, hlt⟩ := w125109 hK1 w505641 w508389 hq.1 (w036682 q hq.1 hq.2)
    exact (w539716 hK1 hsep hq.1 ht hlt).differentiableWithinAt
  · intro q hq
    obtain ⟨t, ht, h1, hlt⟩ := w125109 hK1 w505641 w508389 hq.1 (w036682 q hq.1 hq.2)
    have hσ := w346004 _ hq.1
    rw [w376663 hK1 hsep hq.1 ht (by linarith)]
    exact ⟨⟨ht, hq.1⟩, h1.le⟩
  · rintro ⟨ξ, t⟩ ⟨ht, hΔ⟩ s hs
    simp only [v748001.w938749] at ht hΔ hs ⊢
    set M := 1 + ‖ξ‖ with w357003
    set δ := ‖MvPolynomial.eval ξ Z.w739387‖ with w930953
    have hδ : 0 < δ := norm_pos_iff.2 hΔ
    have hM1 : 1 ≤ M := by simp [M]
    have w654061 : 0 ≤ w142498 ξ := Finset.sum_nonneg fun i _ => by positivity
    have hN : 2 ≤ 2 + w142498 ξ := by linarith
    have hMN : M ≤ 2 + w142498 ξ := by
      have hξ : ‖ξ‖ ≤ 1 + w142498 ξ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have hi : ‖ξ i‖ ^ 2 ≤ w142498 ξ := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        nlinarith [norm_nonneg (ξ i)]
      simp only [M]; linarith
    have w692944 : δ ≤ (2 + w142498 ξ) ^ (c0 + w828703) := by
      calc δ ≤ w366843 * M ^ w828703 := w508389 ξ
        _ ≤ 2 ^ c0 * (2 + w142498 ξ) ^ w828703 := by gcongr
        _ ≤ (2 + w142498 ξ) ^ c0 * (2 + w142498 ξ) ^ w828703 := by gcongr
        _ = (2 + w142498 ξ) ^ (c0 + w828703) := (pow_add _ _ _).symm
    have hi := w466171 (k := 1) (L := L1) (c := c1) (K := 2 * K1) hδ hN
      w692944 hM1 hMN (by positivity) hc1.le (by omega) hs
    have hii := w466171 (k := 0) (L := 0) (c := 0) (K := 1) hδ hN
      w692944 hM1 hMN one_pos (by norm_num) (by omega) hs
    have w171797 := w466171 (k := d) (L := L2 + A) (c := w915672) (K := (n + 1 : ℝ) * κ * K2)
      hδ hN w692944 hM1 hMN (by positivity) hc3.le (by omega) hs
    simp only [pow_zero, mul_one, pow_one] at hi hii
    have w117673 : ‖s - t‖ < v034543 K1 L1 Z ξ / 2 := by
      have : v034543 K1 L1 Z ξ / 2 = δ / (2 * K1 * M ^ L1) := by
        rw [v034543, ← w357003, div_div]; congr 1; ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have hP : ‖w021680 Z.eqn (ξ, s)‖ ≤ K2 * M ^ L2 * ‖s - t‖ := w752278 ξ t s ht hii.le
    have hw : ∀ j, ‖Function.update (Fin.cons s ξ : v506607 (n + 1)) 0 1 j‖ ≤ M := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [M]
      · rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]
        exact (norm_le_pi_norm ξ i).trans (by simp [M])
    set X := κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A / δ ^ d with w836095
    have w966046 : 0 ≤ X := by positivity
    have w876650 : (n + 1 : ℝ) * X < 1 := by
      rw [w836095, mul_div_assoc', div_lt_one (by positivity)]
      calc (n + 1 : ℝ) * (κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A)
          = ‖s - t‖ * ((n + 1 : ℝ) * κ * K2 * M ^ (L2 + A)) := by rw [pow_add]; ring
        _ < δ ^ d := w171797
    have hX1 : X ≤ 1 := by nlinarith
    have w504469 : ∀ j, ‖w382516 κ A Z (Fin.cons s ξ) j‖ ≤ X := by
      intro j
      have w107972 : ‖w382516 κ A Z (Fin.cons s ξ) j‖ = κ * ‖w021680 Z.eqn (ξ, s)‖ *
          ‖Function.update (Fin.cons s ξ : v506607 (n + 1)) 0 1 j‖ ^ A / δ ^ d := by
        simp only [w382516, Fin.tail_cons, Fin.cons_zero, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hκ, δ, ← hd]
      rw [w107972, w836095]
      gcongr
      exact hw j
    refine ⟨⟨by simpa using hΔ, ?_⟩, w376663 hK1 hsep (by simpa using hΔ) (by simpa using ht)
      (by simpa using w117673)⟩
    calc w142498 (w382516 κ A Z (Fin.cons s ξ)) ≤ ∑ _j : Fin (n + 1), X ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (w504469 j) 2
      _ = (n + 1 : ℝ) * X ^ 2 := by simp
      _ ≤ (n + 1 : ℝ) * X := by gcongr; nlinarith
      _ < 1 := w876650

end w439130.w772194
