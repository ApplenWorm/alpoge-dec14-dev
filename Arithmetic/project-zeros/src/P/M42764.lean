module

public import P.M26907
public import P.M79877
public import P.M11702
public import P.M39691
public import P.M33625
public import P.M56903
public import P.M23573
public import P.M91426
public import P.M06734
public import P.M92397
public import P.M08870

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w017958

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w957703 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (p : R.supp) (b : Fin w231743.I) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ), (∀ V j, 0 ≤ σ V j) →
      (∀ V j, σ V j ≤ ((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) / (R.L' p).P) →
    haveI := w231743.w107780
    ∀ X : w131897 → w778835 w231743.w.D w231743.q, w369767 X →
      (Real.sqrt (R.L' p).N₁)⁻¹ * ∑ k : {k : R.w558414 // R.w600635 k = b}, ∑ τ, ∑ j ∈ Finset.range (R.L' p).w646443,
          w225675 ((R.L' p).ℛ.w293067 ((R.L' p).v500975 (w541013.w637528 τ j ((R.L' p).flat w231743.a₀ (R.S k.1) τ j))) w231743.q X) *
            w225675 ((R.L' p).v911147 (σ ((R.L' p).w889942 (τ, j))) (w231743.w246276 / 2) X) +
        (R.L' p).g.β * ((R.L' p).Z ^ k')⁻¹ ≤ w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) / 2 := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨w229224, hR⟩ := w749678.w715390 (L := L)
  obtain ⟨c₁, h₁⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w800670 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max w229224 3) (max c₁ c₂), fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ w402844 (le_trans (by omega) hc) w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := h₂ w402844 (le_trans (by omega) hc) w908345 w066321 c B
  by_cases ha : 0 ≤ a
  swap
  · exact ⟨0, fun w231743 R => absurd R.w128842 ha⟩
  obtain ⟨x₃, w825594, hx₃⟩ := w894846.w600396 a ((a + 12) * cH + 10 * (a + 8))
    (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ha
    (by positivity) (by positivity) (by positivity)
  refine ⟨max (max x₁ x₂) x₃, fun w231743 R hx p b σ w732630 hσ X hX => ?_⟩
  have hx1 : x₁ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ w231743.x := le_trans (le_max_right _ _) hx
  have w622675 : (2 : ℝ) ≤ w231743.x := le_trans w825594 hx3
  obtain ⟨w332825, w480175, -, -, w223311, -, -, -, -, -, w735342, -⟩ := hx₁ w231743 R hx1
  obtain ⟨hm1, w677183, -, -, hpc⟩ := hx₂ w231743 R hx2 p
  obtain ⟨hA1, hA2, w427030⟩ := hx₃ w231743.x hx3
  haveI := w231743.w107780
  set E := R.L' p with hE
  have w034648 : E.v364617 w229224 := w541013.v364617.mono (le_trans (by omega) hc) (R.w487660 p.1 p.2)
  have w164638 : E.v364617 3 := w541013.v364617.mono (le_trans (by omega) hc) (R.w487660 p.1 p.2)
  have hmn : w231743.w246276 ≤ E.sc.n := by exact_mod_cast w677183.trans E.w941426
  have w293533 : 1 ≤ w231743.w246276 := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range (E.w646443 + 1),
      ∑ k : {k : R.w558414 // R.w600635 k = b}, R.S k.1 (E.w196953 ^ i * τ) (u + i * Real.log E.P) ≤
        (w231743.w246276 : ℝ) / 2 := by
    intro τ u
    calc _ = ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
          R.S k (E.w196953 ^ i * τ) (u + i * Real.log E.P) :=
          Finset.sum_congr rfl fun i _ => (w317590.w173056 R.w600635 b
            (fun k => R.S k (E.w196953 ^ i * τ) (u + i * Real.log E.P))).symm
      _ ≤ _ := w480175 p b τ u
  have w646646 : (0 : ℝ) ≤ (w231743.w246276 : ℝ) / 2 := by positivity
  have w858944 : ∀ (k : {k : R.w558414 // R.w600635 k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      E.flat w231743.a₀ (R.S k.1) τ j ≤ w231743.w246276 / 2 := by
    intro k τ j
    have h : (E.flat w231743.a₀ (R.S k.1) τ j : ℝ) ≤ (w231743.w246276 : ℝ) / 2 :=
      w317590.w276304 (w332825 p b) w646646 hM k τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : (E.flat w231743.a₀ (R.S k.1) τ j : ℝ) * 2 ≤ w231743.w246276)
  have hdisj : ∀ k k' : {k : R.w558414 // R.w600635 k = b}, k ≠ k' → ∀ τ j,
      E.flat w231743.a₀ (R.S k.1) τ j = 0 ∨ E.flat w231743.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' w058584 τ j
    by_cases h : E.flat w231743.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (w317590.w146585 (w332825 p b) w058584 τ j h)
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have w132172 : (1 : ℝ) ≤ w231743.x := by linarith
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos (by linarith [R.w472339]) _) R.w723118
  have ha₀ : 0 < w231743.a₀ := by
    show 0 < w231743.h * w231743.x
    positivity
  have w460004 : 5 ≤ E.P := E.w982104
  have w094430 : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
  have w011886 : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le w094430]
    have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast w460004
    linarith [Real.exp_one_lt_d9]
  have w533376 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have hβ : E.g.β = w231743.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show E.g.β = R.β from R.w174129 p.1 p.2, R.β_eq]
    rfl
  have w158248 : (E.P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    have hmem := (R.mem_supp p.1).1 p.2
    have hP : (E.P : ℕ) ≤ R.q₀ ^ 2 := by
      rcases hmem with h | h
      · exact h.2
      · have h1 := R.w423972
        have h2 := R.w101647
        have h3 : R.q₀ ≤ R.q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
        show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
        omega
    exact_mod_cast hP
  have hη : 0 < E.g.η := E.g.w890138
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  have w543778 : 0 < (E.N₁ : ℝ) * E.g.η := by positivity
  have w727727 : w231743.x ^ (2 * (a + 30)) ≤ E.N₁ := by
    rw [show E.N₁ = ⌈w231743.x ^ (2 * (a + 30))⌉₊ from R.w968816 p.1 p.2]
    exact Nat.le_ceil _
  have hm₁ : (E.m₁ : ℝ) ≤ Real.log E.P * w231743.x ^ (a + 30) + 1 := by
    rw [show E.m₁ = ⌈Real.log (p.1.1.P : ℕ) * w231743.x ^ (a + 30)⌉₊ from R.w067251 p.1 p.2]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨w146387, w927803⟩ := w119176.w380340 w132172 ha w727727 hm₁ w011886 E.w484530
  have w706792 : Real.log (2 * (R.q₀ : ℝ) ^ 3) ≤ 3 + 3 * ((a + 12) * cH + 10 * (a + 8)) * Real.log w231743.x :=
    w119176.w141350 w132172 w533376 R.w993878
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w247349 : (0 : ℝ) < E.Z := by linarith
  have w139404 : w231743.x ^ (120 : ℝ) ≤ E.Z := by
    have h1 : w231743.x ^ (120 : ℝ) ≤ w231743.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le w132172 (by linarith)
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ w533376
    have h3 := R.w357577
    have h4 : 0 ≤ w231743.x ^ (4 * (a + 30)) := by positivity
    show w231743.x ^ (120 : ℝ) ≤ R.Z
    nlinarith
  have w985095 : Real.log E.Z ≤
      40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log w231743.x := by
    have h := Real.log_le_log w247349 R.w319990
    rwa [Real.log_rpow hx0] at h
  have w922451 : 0 ≤ Real.log w231743.x := Real.log_nonneg w132172
  have w221092 : (Fintype.card E.w.D : ℝ) * Real.log w231743.q ≤
      2 * (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * w231743.x ^ 2 *
        Real.log w231743.x := by
    have hD : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      have h := Real.log_le_log (by positivity) E.pow_le
      rwa [Real.log_pow] at h
    have hD1 : (Fintype.card E.w.D : ℝ) ≤ Real.log E.Z := by
      have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
      exact le_trans (le_mul_of_one_le_right h0 w011886) hD
    have w094685 := w231743.w141350
    have w190203 : 0 ≤ Real.log w231743.q := le_trans (by positivity) w231743.w455381
    have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
    calc (Fintype.card E.w.D : ℝ) * Real.log w231743.q ≤ Fintype.card E.w.D * (2 * w231743.x ^ 2) :=
          mul_le_mul_of_nonneg_left w094685 h0
      _ ≤ (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log w231743.x) *
            (2 * w231743.x ^ 2) := mul_le_mul_of_nonneg_right (hD1.trans w985095) (by positivity)
      _ = _ := by ring
  have w203289 : (1 : ℝ) ≤ ((w231743.w246276 / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have w444788 : ((w231743.w246276 / 2 : ℕ) : ℝ) ≤ w231743.x * Real.log w231743.x ^ 2 + 1 := by
    have h1 : ((w231743.w246276 / 2 : ℕ) : ℝ) ≤ w231743.w246276 := by exact_mod_cast Nat.div_le_self _ _
    have h2 : (w231743.w246276 : ℝ) ≤ w231743.x * Real.log w231743.x ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hs : ((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) / E.P ≤ w231743.w226739 p.1 := by
    have h2 : ((w231743.w246276 / 2 : ℕ) : ℝ) * 2 ≤ w231743.w246276 := by exact_mod_cast Nat.div_mul_le_self w231743.w246276 2
    show _ ≤ (w231743.w246276 : ℝ) * w231743.a₀ / E.P
    rw [div_le_div_iff_of_pos_right w094430, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 ha₀.le
  have w252251 : 0 ≤ w231743.w226739 p.1 := by
    show 0 ≤ (w231743.w246276 : ℝ) * w231743.a₀ / E.P
    positivity
  have w828013 : E.Z ^ 3 ≤ E.sc.T := w164638.2.1
  have w735590 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) w828013
  obtain ⟨Pm, w022361⟩ : ∃ Pm : ℝ, Pm = ((w231743.w246276 / 2 : ℕ) : ℝ) * (((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) / E.P) *
      Real.sqrt (Fintype.card E.w.D * Real.log w231743.q) := ⟨_, rfl⟩
  have hπ : ∀ (τ : L ≃ₐ[ℚ] L) (j : ℕ), w225675 (E.v911147 (σ (E.w889942 (τ, j))) (w231743.w246276 / 2) X) ≤ Pm := fun τ j =>
    w022361 ▸ w052066.w230705 E _ (w732630 _) (hσ _) X hX
  have hP0 : 0 ≤ Pm := le_trans (w603083 _) (hπ 1 0)
  have hy : ∀ (k : {k : R.w558414 // R.w600635 k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      w225675 (E.ℛ.w293067 (E.v500975 (w541013.w637528 τ j (E.flat w231743.a₀ (R.S k.1) τ j))) w231743.q X) ≤
        Real.sqrt (E.flat w231743.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹ := by
    intro k τ j
    have w604799 : E.w323743 w231743.w246276 (E.v500975 (w541013.w637528 τ j (E.flat w231743.a₀ (R.S k.1) τ j))) w231743.q := by
      refine ⟨w293533, hmn, w677183, w541013.w481474.w680212 E (fun τ' j' => ?_), w223311⟩
      unfold w541013.w637528
      split_ifs
      · exact (w858944 k τ j).trans (Nat.div_le_self _ _)
      · exact Nat.zero_le _
    have h := hR E w034648 w231743.w246276 w231743.q τ j _ X w604799 hX
    have hu : (Real.sqrt (E.flat w231743.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η)) ^ 2 =
        (E.flat w231743.a₀ (R.S k.1) τ j : ℝ) * (E.N₁ * E.g.η) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt w543778.le]
    have w573381 : ((E.sc.T)⁻¹) ^ 2 = (E.sc.T ^ 2)⁻¹ := inv_pow _ _
    have hu0 : 0 ≤ Real.sqrt (E.flat w231743.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) := by positivity
    have w961853 : 0 ≤ (E.sc.T)⁻¹ := inv_nonneg.2 w735590.le
    have hy0 := w603083 (E.ℛ.w293067 (E.v500975 (w541013.w637528 τ j (E.flat w231743.a₀ (R.S k.1) τ j))) w231743.q X)
    calc _ = Real.sqrt (w225675 (E.ℛ.w293067 (E.v500975 (w541013.w637528 τ j (E.flat w231743.a₀ (R.S k.1) τ j))) w231743.q X) ^ 2) :=
          (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((Real.sqrt (E.flat w231743.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, hu, w573381]
          linarith [mul_nonneg hu0 w961853]
      _ = _ := Real.sqrt_sq (add_nonneg hu0 w961853)
  have hsum : ∑ k : {k : R.w558414 // R.w600635 k = b}, ∑ τ, ∑ j ∈ Finset.range E.w646443,
      w225675 (E.ℛ.w293067 (E.v500975 (w541013.w637528 τ j (E.flat w231743.a₀ (R.S k.1) τ j))) w231743.q X) *
        w225675 (E.v911147 (σ (E.w889942 (τ, j))) (w231743.w246276 / 2) X) ≤
      (∑ k : {k : R.w558414 // R.w600635 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443,
          Real.sqrt (E.flat w231743.a₀ (R.S k.1) τ j)) * (Real.sqrt (E.N₁ * E.g.η) * Pm) +
        (Fintype.card {k : R.w558414 // R.w600635 k = b} : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ((E.w646443 : ℝ) * ((E.sc.T)⁻¹ * Pm))) := by
    calc _ ≤ ∑ k : {k : R.w558414 // R.w600635 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443,
          (Real.sqrt (E.flat w231743.a₀ (R.S k.1) τ j) * (Real.sqrt (E.N₁ * E.g.η) * Pm) + (E.sc.T)⁻¹ * Pm) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => ?_
          have h := mul_le_mul (hy k τ j) (hπ τ j) (w603083 _)
            (add_nonneg (by positivity) (inv_nonneg.2 w735590.le))
          exact h.trans (le_of_eq (by ring))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          Finset.card_univ, nsmul_eq_mul]
  have hq3 : (1 : ℝ) ≤ 2 * (R.q₀ : ℝ) ^ 3 := by
    have := one_le_pow₀ (n := 3) w533376
    linarith
  have w632629 : 0 ≤ Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η) :=
    div_nonneg (Real.log_nonneg hq3) w543778.le
  have w725415 := w158522.w349383 (G := L ≃ₐ[ℚ] L) E.w646443 (w231743.w246276 / 2)
    (fun (k : {k : R.w558414 // R.w600635 k = b}) τ j => E.flat w231743.a₀ (R.S k.1) τ j) _ w858944 hdisj
    (fun k τ j h => w119176.w369157 E hβ ha₀ (by linarith) (hpc k.1 τ j h).2) w632629
  have hcard : (Fintype.card {k : R.w558414 // R.w600635 k = b} : ℝ) ≤ E.Z :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) w735342
  have w344882 : (E.w646443 : ℝ) ≤ E.Z := by
    have h1 : (E.g.K : ℝ) ≤ E.Z := E.w755441
    have h2 : (E.g.K : ℝ) = E.N₁ * E.w646443 := by exact_mod_cast E.w749008
    have h3 : (0 : ℝ) ≤ E.w646443 := Nat.cast_nonneg _
    rw [h2] at h1
    exact le_trans (le_mul_of_one_le_left h3 (by linarith)) h1
  have w765622 : 0 ≤ (Real.sqrt E.N₁)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have w133564 : 0 < Real.sqrt (E.N₁ * E.g.η) := Real.sqrt_pos.2 w543778
  have hs0 : 0 ≤ ((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) / E.P :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) w094430.le
  have hsF : Real.sqrt ((w231743.w246276 / 2 : ℕ) : ℝ) ≤ ((w231743.w246276 / 2 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : ((w231743.w246276 / 2 : ℕ) : ℝ) ≤ ((w231743.w246276 / 2 : ℕ) : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  have w630745 := Real.sqrt_le_sqrt w221092
  have w857782 := w119176.w841050 (iN := (Real.sqrt E.N₁)⁻¹) (cN := Real.sqrt (E.N₁ * E.g.η)) (Pm := Pm)
    (Sf := ∑ k : {k : R.w558414 // R.w600635 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443,
      Real.sqrt (E.flat w231743.a₀ (R.S k.1) τ j))
    (J := Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η)) (L₀ := Real.log (2 * (R.q₀ : ℝ) ^ 3))
    w765622 w133564 w725415 (by rw [Real.mul_self_sqrt w543778.le]) w146387 (Nat.cast_nonneg _) (Real.log_nonneg hq3) w706792
    (Real.sqrt_nonneg _) hsF w444788 w022361 hs0 hs (Real.sqrt_nonneg _) w630745 hA1
  have w084368 : E.Z⁻¹ ≤ w231743.x ^ (-120 : ℝ) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (by positivity) w139404
  have w944431 := w119176.w388113 (iN := (Real.sqrt E.N₁)⁻¹)
    (w151872 := (Fintype.card {k : R.w558414 // R.w600635 k = b} : ℝ)) (w646443 := (E.w646443 : ℝ)) (Pm := Pm)
    w765622 w927803 (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _) w344882 w081952 w828013 w084368 w022361
      (by linarith) w444788 hs0 hs (Real.sqrt_nonneg _) w630745 hA2
  have w599381 : E.g.β * (E.Z ^ k')⁻¹ ≤ w231743.w226739 p.1 * (w231743.x ^ (-8 : ℝ) / 8) := by
    have hz : (E.Z ^ k')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w081952)
    have w814361 : 0 ≤ E.g.β := E.g.w751549.le
    have w975906 : (0 : ℝ) < R.q₀ := by linarith
    have h80 : ((R.q₀ : ℝ))⁻¹ ≤ w231743.x ^ (-80 : ℝ) := by
      rw [Real.rpow_neg hx0.le]
      apply inv_anti₀ (by positivity)
      have hc0 : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
      have h1 : w231743.x ^ (80 : ℝ) ≤ w231743.x ^ ((a + 12) * cH + 10 * (a + 8)) :=
        Real.rpow_le_rpow_of_exponent_le w132172 (by linarith)
      exact h1.trans R.w313123
    have w143200 : w231743.a₀ / (R.q₀ : ℝ) ^ 2 ≤ w231743.w226739 p.1 := by
      show _ ≤ (w231743.w246276 : ℝ) * w231743.a₀ / E.P
      have hm : (1 : ℝ) ≤ w231743.w246276 := by exact_mod_cast w293533
      calc w231743.a₀ / (R.q₀ : ℝ) ^ 2 ≤ w231743.a₀ / E.P := div_le_div_of_nonneg_left ha₀.le w094430 w158248
        _ ≤ (w231743.w246276 : ℝ) * w231743.a₀ / E.P := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (div_nonneg ha₀.le w094430.le) hm
    have heq : E.g.β = w231743.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by
      rw [hβ]
      field_simp
      try ring
    calc E.g.β * (E.Z ^ k')⁻¹ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left hz w814361
      _ = w231743.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by rw [mul_one, heq]
      _ ≤ w231743.w226739 p.1 * w231743.x ^ (-80 : ℝ) := mul_le_mul w143200 h80 (inv_nonneg.2 w975906.le) w252251
      _ ≤ w231743.w226739 p.1 * (w231743.x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left w427030 w252251
  have w641368 : 0 ≤ w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) := mul_nonneg w252251 (Real.rpow_nonneg hx0.le _)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum w765622) le_rfl) ?_
  rw [mul_add]
  linarith

end w920300.w017958

end
