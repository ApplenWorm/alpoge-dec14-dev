module

public import P.M22158
public import P.M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w820556

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

private theorem w643784 (g : w566519) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) :
    i = j := by
  simp only [w566519.w158275, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.w890138.le))
      g.w751549.le
  by_contra w713276
  rcases Nat.lt_or_gt_of_ne w713276 with h | h
  · exact absurd (hi.2.trans (key i j h)) (not_le.mpr hj.1)
  · exact absurd (hj.2.trans (key j i h)) (not_le.mpr hi.1)

private theorem w176661 (g : w566519) (n m i₀ kl w202795 : ℕ) (hmn : m ≤ n) (hK : i₀ + w202795 ≤ g.K) :
    w849085 n (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1)) ∧
      g.w616240 (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1)) ∧
      ∀ d μ, Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1) d μ ≤ 1 := by
  classical
  have hle : ∀ μ, (w019855 g i₀ kl w202795).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun μ =>
    Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  have hle' : ∀ d μ, Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1) d μ ≤ 1 := fun d μ => by
    simp only [Cone.w398937]
    split_ifs
    · exact hle μ
    · exact zero_le_one
  have hmeas : MeasurableSet (w019855 g i₀ kl w202795) := by
    unfold w019855
    exact Finset.measurableSet_biUnion _ (fun i _ => by unfold w566519.w158275; exact measurableSet_Ioc)
  have key : ∀ i ν, ν ∈ g.w158275 i →
      (ν ∈ w019855 g i₀ kl w202795 ↔ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795)) := by
    intro i ν hν
    simp only [w019855, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, w199724⟩
      obtain rfl := w643784 g hν w199724
      exact hj
    · intro h
      exact ⟨i, h, hν⟩
  refine ⟨⟨fun d => ?_, ⟨1, hle'⟩, fun d μ => ?_, fun d hd => ?_⟩, ⟨fun d i _ μ hμ μ' hμ' => ?_, fun d μ hμ => ?_⟩,
    hle'⟩
  · simp only [Cone.w398937]
    split_ifs
    · exact measurable_one.indicator hmeas
    · exact measurable_zero
  · simp only [Cone.w398937]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · simp
    · exact le_rfl
  · simp only [Cone.w398937]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  · simp only [Cone.w398937]
    split_ifs
    · simp only [Set.indicator_apply, key i μ hμ, key i μ' hμ', Pi.one_apply]
    · rfl
  · simp only [Cone.w398937]
    split_ifs
    · have hnot : μ ∉ w019855 g i₀ kl w202795 := by
        intro hb
        simp only [w019855, Set.mem_iUnion, exists_prop, Finset.mem_Ico] at hb
        obtain ⟨j, ⟨_, hj⟩, w257032⟩ := hb
        exact hμ j (by omega) w257032
      simp [hnot]
    · rfl

private theorem w999743 {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (B M : ℕ) (hM1 : 1 ≤ M)
    (hM : ((m : ℝ) + 1) * 6 ^ m * K ≤ M) :
    w920300.Filter.w518834 K (fun i : Fin (m + 1) => B * M ^ (m - (i : ℕ))) := by
  intro i
  dsimp only
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have w844882 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  by_cases hi : (i : ℕ) < m
  · obtain ⟨d, hd⟩ : ∃ d, m - (i : ℕ) = d + 1 := ⟨m - (i : ℕ) - 1, by omega⟩
    have w220495 : ∀ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
        ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (((B * M ^ (m - (l : ℕ)) : ℕ) : ℝ)) * K ≤
          6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have w425870 : (i : ℕ) < l := hl
      have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
      have h1 : ((l : ℕ).choose i : ℝ) ≤ 2 ^ m := by
        calc ((l : ℕ).choose i : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by exact_mod_cast Nat.choose_le_two_pow _ _
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hlm
      have h2 : (3 : ℝ) ^ ((l : ℕ) - i) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (M : ℝ) ^ (m - (l : ℕ)) ≤ (M : ℝ) ^ d := pow_le_pow_right₀ w844882 (by omega)
      have w911673 : (6 : ℝ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
      push_cast
      rw [w911673]
      gcongr
    have hcard : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) ≤ m + 1 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) (fun l => i < l)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have s1 := (Finset.sum_le_sum w220495)
    rw [Finset.sum_const, nsmul_eq_mul] at s1
    have s2 : ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤ (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) := by
      have e : (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) = B * (M : ℝ) ^ d * M := by
        push_cast
        rw [hd, pow_succ, ← mul_assoc]
      rw [e]
      have w332441 : 0 ≤ (B : ℝ) * (M : ℝ) ^ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM w332441]
    have w624511 : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤
        ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    exact s1.trans (w624511.trans s2)
  · have hemp : Finset.univ.filter (fun l : Fin (m + 1) => i < l) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l _ h
      have h' : (i : ℕ) < l := h
      have := l.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private theorem w929223 {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  refine ⟨?_, ?_, ?_⟩
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc b = 1 * b := (one_mul b).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc c = 1 * c := (one_mul c).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_right hab (by linarith)

set_option maxHeartbeats 800000 in
theorem w188763 (hH : w416668) : ∀ c₁ : ℕ, ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 → sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
      w386538 c sc g sc.e⁻¹ → (g.β * sc.e⁻¹) ^ c ≤ sc.G → sc.τ ≤ (sc.e⁻¹ ^ c)⁻¹ →
    ∀ w223642 : ℝ, Real.log w223642 ≤ Θ ^ 2 →
    ∃ (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (∀ i, max 1 w223642 * (g.β * sc.T) ^ c₁ ≤ Q' i) ∧ (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧ w518834 ((g.β * sc.T) ^ c₁) Q' ∧
      Nonempty (∀ i, w.w514595 sc (Q' i) (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1))) ∧
      ∃ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  intro c₁
  obtain ⟨cF, hF⟩ := w251056 hH
  refine ⟨0, 4000 * (c₁ + cF + 10), ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS w981415 hW hG hτ w223642 w279686
  have hc : cF ≤ 4000 * (c₁ + cF + 10) := by omega
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have he0 := sc.w126749
  have w706548 : sc.T ≤ sc.e⁻¹ := (le_inv_comm₀ w404670 he0).2 (by simpa [one_div] using sc.w174030)
  have he1 : (1 : ℝ) ≤ sc.e⁻¹ := w857782.trans w706548
  have w143720 : w386538 cF sc g sc.e⁻¹ := w386538.w635123 hW he1 hc
  obtain ⟨⟨-, w665466⟩, w970608⟩ := hE.w654594
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w970608.2.2.1
  have w662259 : (1 : ℝ) ≤ g.β * sc.e⁻¹ := one_le_mul_of_one_le_of_one_le w195375 he1
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w927910 : (g.β * sc.e⁻¹) ^ cF ≤ sc.G := (pow_le_pow_right₀ w662259 hc).trans hG
  have w268580 : sc.τ ≤ (sc.e⁻¹ ^ cF)⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ he1 hc))
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.w654244]; norm_num)
  have w726002 : sc.lo ≤ sc.Y := (sc.w694196 P₀ hP₀).1.trans (sc.w694196 P₀ hP₀).2
  have w985273 : (g.β * sc.e⁻¹) ^ cF ≤ sc.lo := (pow_le_pow_right₀ w662259 hc).trans hW.2.2.2.1
  have w722820 : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ w662259).trans w985273).trans w726002
  have w597482 : (0 : ℝ) < sc.Y := by linarith
  have w560400 : g.β ≤ sc.Y := by
    have h1 : g.β ≤ g.β ^ (4000 * (c₁ + cF + 10)) := le_self_pow₀ w195375 (by omega)
    have h2 : g.β ^ (4000 * (c₁ + cF + 10)) ≤ (g.β * sc.T) ^ (4000 * (c₁ + cF + 10)) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) w857782) _
    exact ((h1.trans h2).trans w970608.2.2.2.1).trans w726002
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have w000959 : sc.T = u ^ (4000 : ℕ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w150177 : sc.T ^ (1 / 2000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w910656 : sc.T ^ (1 / 1000 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have hΘ := hS.w076532
  have w116539 : Θ ^ (c₁ + cF + 10) ≤ u := by
    have h : (Θ ^ (c₁ + cF + 10)) ^ (4000 : ℕ) ≤ u ^ (4000 : ℕ) := by
      rw [← w000959, ← pow_mul, mul_comm]; exact hS.w241964
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have w573712 : Θ ≤ u := (le_self_pow₀ (by linarith) (by omega)).trans w116539
  have hc0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have w000973 : 10 ^ 6 * ((c₁ : ℝ) + 1) ≤ u := by
    have hb : (c₁ : ℝ) + 1 ≤ 100 ^ c₁ := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) c₁
      norm_num at this
      linarith
    have w715732 : (100 : ℝ) ^ (c₁ + cF + 10) ≤ Θ ^ (c₁ + cF + 10) := pow_le_pow_left₀ (by norm_num) hΘ _
    have h2 : (100 : ℝ) ^ c₁ * 100 ^ 10 ≤ 100 ^ (c₁ + cF + 10) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (10 : ℝ) ^ 6 * ((c₁ : ℝ) + 1) ≤ 100 ^ c₁ * 100 ^ 10 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) c₁]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have w952903 : (m : ℝ) ≤ u := by
    have h1 : (m : ℝ) ≤ r := by exact_mod_cast hS.w340158
    linarith [hS.r_le]
  have w146394 : Real.log sc.Y ≤ u := hS.w767261.trans w573712
  have w331395 : Real.log g.β ≤ u := (Real.log_le_log (by linarith) w560400).trans w146394
  have w154330 : Real.log sc.T ≤ 4000 * u := by
    rw [w000959, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu0
    push_cast
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g.β * sc.T) ^ c₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ w320978
  have w913212 : Real.log K ≤ c₁ * (4001 * u) := by
    rw [hK, Real.log_pow, Real.log_mul (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  have hR1 : (1 : ℝ) ≤ max 1 w223642 := le_max_left _ _
  have w594416 : Real.log (max 1 w223642) ≤ u ^ 2 := by
    have w155282 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) w573712 2
    rcases le_or_gt w223642 1 with h | h
    · rw [max_eq_left h, Real.log_one]; positivity
    · rw [max_eq_right h.le]; linarith
  obtain ⟨w421781, w588374⟩ : ∃ w421781 : ℝ, w421781 = sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF := ⟨_, rfl⟩
  have w792867 : 1 ≤ w421781 := by
    rw [w588374]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ w722820) (one_le_pow₀ w662259)
  have w676164 : Real.log w421781 ≤ u ^ 4 / 4 + u := by
    rw [w588374, Real.log_mul (pow_pos w597482 _).ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h1 : Real.log ((g.β * sc.e⁻¹) ^ cF) ≤ Real.log sc.Y :=
      Real.log_le_log (pow_pos (by linarith) _) (w985273.trans w726002)
    have h2 := w981415
    rw [w910656] at h2
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (u ^ 2) * (max 1 w223642 * K) * w421781 := ⟨_, rfl⟩
  have w400209 : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (by positivity)
  have hRK : 1 ≤ max 1 w223642 * K := one_le_mul_of_one_le_of_one_le hR1 hK1
  obtain ⟨hXE, w893875, w889601⟩ := w929223 w400209 hRK w792867
  rw [← hX] at hXE w893875 w889601
  have hX1 : 1 ≤ X := w400209.trans hXE
  have w345303 : Real.log X ≤ u ^ 2 + (u ^ 2 + c₁ * (4001 * u)) + (u ^ 4 / 4 + u) := by
    have w076856 : 0 < Real.exp (u ^ 2) := Real.exp_pos _
    have w685234 : 0 < max 1 w223642 * K := by linarith
    rw [hX, Real.log_mul (mul_pos w076856 w685234).ne' (by linarith : (0 : ℝ) < w421781).ne',
      Real.log_mul w076856.ne' w685234.ne', Real.log_exp,
      Real.log_mul (by linarith : (0 : ℝ) < max 1 w223642).ne' (by linarith : (0 : ℝ) < K).ne']
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈X⌉₊ := ⟨_, rfl⟩
  have hXB : X ≤ B := by rw [hB]; exact Nat.le_ceil X
  have w347809 : (B : ℝ) ≤ 2 * X := by
    rw [hB]; linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
  have hB1 : 1 ≤ B := by exact_mod_cast hX1.trans hXB
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈K⌉₊ * ((m + 1) * 6 ^ m) := ⟨_, rfl⟩
  have hKc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have w071795 : (⌈K⌉₊ : ℝ) ≤ 2 * K := by linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have w540948 : (M : ℝ) = (⌈K⌉₊ : ℝ) * (((m : ℝ) + 1) * 6 ^ m) := by rw [hM]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * 6 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have w315479 : ((m : ℝ) + 1) * 6 ^ m * K ≤ M := by
    rw [w540948, mul_comm]; exact mul_le_mul_of_nonneg_right hKc (by linarith)
  have w216570 : (1 : ℝ) ≤ M := by rw [w540948]; exact one_le_mul_of_one_le_of_one_le (hK1.trans hKc) hP1
  have hM1 : 1 ≤ M := by exact_mod_cast w216570
  have w011886 : Real.log (((m : ℝ) + 1) * 6 ^ m) ≤ 6 * u := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith [mul_le_mul_of_nonneg_left h2 hm0]
  have w260099 : Real.log M ≤ 1 + c₁ * (4001 * u) + 6 * u := by
    have w646646 : (0 : ℝ) < M := by linarith
    have h1 : Real.log M ≤ Real.log (2 * K * (((m : ℝ) + 1) * 6 ^ m)) :=
      Real.log_le_log w646646 (by rw [w540948]; exact mul_le_mul_of_nonneg_right w071795 (by linarith))
    rw [Real.log_mul (by linarith : (0 : ℝ) < 2 * K).ne' (by linarith : (0 : ℝ) < ((m : ℝ) + 1) * 6 ^ m).ne',
      Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < K).ne'] at h1
    linarith [Real.log_two_lt_d9]
  have w119461 : ∀ i : Fin (m + 1), Real.log ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ u ^ 4 / 2 := by
    intro i
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
    push_cast
    rw [Real.log_mul hB0.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have w837082 : Real.log B ≤ 1 + Real.log X := by
      have h := Real.log_le_log hB0 w347809
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_two_lt_d9]
    have w996379 : 0 ≤ Real.log M := Real.log_nonneg w216570
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ) ≤ u := by
      have : ((m - (i : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      linarith
    have h3 : ((m - (i : ℕ) : ℕ) : ℝ) * Real.log M ≤ u * (1 + c₁ * (4001 * u) + 6 * u) :=
      mul_le_mul hmi w260099 w996379 hu0.le
    have hu2 : u ≤ u ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hu0.le hu1
    have w475049 : c₁ * u ≤ c₁ * u ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hc0 hu0.le) hu1
    have w303567 : 11 + 8002 * (c₁ : ℝ) ≤ u / 100 := by linarith
    have w824431 : u ^ 2 * (11 + 8002 * (c₁ : ℝ)) ≤ u ^ 2 * (u / 100) :=
      mul_le_mul_of_nonneg_left w303567 (sq_nonneg u)
    have w353047 : u ^ 2 * (u / 100) ≤ u ^ 4 / 4 := by
      have := mul_nonneg (pow_nonneg hu0.le 3) (show (0 : ℝ) ≤ u / 4 - 1 / 100 by linarith)
      linarith
    linarith
  have w780719 : u ^ 4 / 2 ≤ sc.T := by
    rw [← w910656]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h2 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    linarith
  have w332728 : ∀ i : Fin (m + 1), (0 : ℝ) < ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact mul_pos (by exact_mod_cast hB1) (pow_pos (by linarith) _)
  have w775879 : ∀ i : Fin (m + 1), ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro i
    rw [← Real.exp_log (w332728 i)]
    exact Real.exp_le_exp.mpr ((w119461 i).trans w780719)
  have w898619 : ∀ i : Fin (m + 1), (B : ℝ) ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ w216570)
  have w046396 : ∀ i : Fin (m + 1),
      sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    rw [← w588374]
    exact (w889601.trans hXB).trans (w898619 i)
  obtain ⟨hst, hon, hle⟩ := w176661 g sc.n m i₀ kl w202795 (hS.w340158.trans hS.r_le_n) hS.w242219
  have w449987 : ∀ i : Fin (m + 1), NeZero (B * M ^ (m - (i : ℕ))) := fun i =>
    NeZero.of_pos (Nat.mul_pos hB1 (pow_pos hM1 _))
  have hϖ : (ϖ : ℝ) ≤ sc.G := by
    rw [hS.w631386]
    have h1 : Real.exp (i₀ * g.η) ≤ sc.T := by
      refine le_trans (Real.exp_le_exp.mpr ?_) w970608.2.1
      have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (show i₀ ≤ g.K by have := hS.w242219; omega)
      exact mul_le_mul_of_nonneg_right this g.w890138.le
    have h2 : g.β * sc.T ≤ sc.G := le_trans (le_self_pow₀ w320978 (by omega)) hE.w641148
    have : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  rw [← hK]
  refine ⟨fun i => B * M ^ (m - (i : ℕ)), w449987, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · exact (w893875.trans hXB).trans (w898619 i)
  · rw [w150177, ← Real.log_exp (u ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((hXE.trans hXB).trans (w898619 i))
  · rw [w910656]
    exact w119461 i
  · exact w999743 (by linarith) B M hM1 w315479
  · exact ⟨fun i => by
      haveI := w449987 i
      exact (hF w sc g sc.e⁻¹ w706548 (by rw [inv_inv]) w143720 w927910 w268580 w665466 _ _ hst hon hle (w046396 i) (w775879 i)).some⟩
  · refine ⟨⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have h0 : 0 ≤ (ϖ : ℝ) * sc.G ^ 2 := by positivity
    have hc' := Nat.ceil_lt_add_one h0
    have w005050 : 100 ≤ sc.G := by linarith [sc.w935568, sc.w487912]
    have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hϖ (sq_nonneg sc.G)]
    have h4 : sc.G ^ 3 + 1 ≤ sc.G ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.G - 1 by linarith)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 3), one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ sc.G)]
    linarith

end w920300.Filter.w820556
