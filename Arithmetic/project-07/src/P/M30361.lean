module
public import P.M16584

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428.w362550

theorem w950629 {M s : ℝ} (hM : 0 ≤ M) (hs : 1 + M ≤ s) : 1 ≤ s ∧ M ≤ s ^ 6 := by
  have hs1 : 1 ≤ s := by linarith
  refine ⟨hs1, ?_⟩
  calc M ≤ s := by linarith
    _ = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)

theorem w205150 (γ : ℕ → ℕ → ℝ) (r u v : ℝ) :
    w650713 (w529298 r + γ) u v = u ^ 3 * v - r * v ^ 3 + w650713 γ u v := by
  rw [w829128, w648435]

theorem w149751 {γ : ℕ → ℕ → ℝ} (hγ : w476273 γ 48) (u v b : ℝ) :
    w650713 γ u (v + b) =
      w650713 γ u v + w593185 γ 0 1 u v * b + w593185 γ 0 2 u v * b ^ 2 := by
  have w214862 : w593185 γ 0 3 u v = 0 := w943494 hγ (by norm_num) u v
  have h := w049632 γ u v 0 b
  rw [add_zero] at h
  rw [h]
  simp [Finset.sum_range_succ, w214862, w558051]

theorem w959793 {γ : ℕ → ℕ → ℝ} (hγ : w476273 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ K₂ s₁ : ℝ, 1 ≤ K₂ ∧ 1 ≤ s₁ ∧ ∀ s u₀ v₀ u₁ v₁ : ℝ, s₁ ≤ s → w923736 e s u₀ v₀ →
      w923736 e s u₁ v₁ → |w650713 (w529298 r + γ) u₀ v₀| ≤ s ^ 27 →
      |w650713 (w529298 r + γ) u₁ v₁| ≤ s ^ 27 → 1 ≤ |u₁ - u₀| →
        |u₁ - u₀| ≤ s ^ 12 → |v₁ - v₀| ≤ K₂ * |u₁ - u₀| * s ^ 6 := by
  obtain ⟨K₁, hK₁⟩ := w021077 hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hH : w476273 (w529298 r + γ) 54 := (w764559 r).add (hγ.mono (by norm_num))
  have hcb : 0 ≤ w560409 γ := by
    unfold w560409
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 20 * w560409 (w529298 r + γ) * K ^ 7 := ⟨_, rfl⟩
  have w819175 : 0 ≤ C := by
    have : 0 ≤ w560409 (w529298 r + γ) := by
      unfold w560409
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (2 * |K₁| + w560409 γ * K ^ 7 + w560409 γ * K ^ 7 * (2 * K)) / (e ^ 3 / 2) :=
    ⟨_, rfl⟩
  have w166399 : 0 < e ^ 3 / 2 := by positivity
  have w646646 : 0 ≤ M := by rw [hM]; positivity
  have w262441 : M * (e ^ 3 / 2) =
      2 * |K₁| + w560409 γ * K ^ 7 + w560409 γ * K ^ 7 * (2 * K) := by
    rw [hM]; field_simp
  refine ⟨1 + 2 * (2 + C) / e ^ 3, 1 + M, ?_, by linarith, ?_⟩
  · have : 0 ≤ 2 * (2 + C) / e ^ 3 := by positivity
    linarith
  intro s u₀ v₀ u₁ v₁ hs hb₀ hb₁ w004413 hH₁ w350689 ha
  obtain ⟨hs1, w940935⟩ := w950629 w646646 hs
  obtain ⟨w407711, hv₀⟩ := w923736.v434802 he hs1 hb₀
  obtain ⟨hu₁, hv₁⟩ := w923736.v434802 he hs1 hb₁
  rw [← hK] at w407711 hv₀ hu₁ hv₁
  have hφ₀ := hK₁ s u₀ v₀ hs1 hb₀ w004413
  have hφ₁ := hK₁ s u₁ v₁ hs1 hb₁ hH₁
  obtain ⟨w108206, -, w555792, -⟩ := id hb₀
  obtain ⟨-, -, w986913, -⟩ := id hb₁
  have hs0 : 0 < s := by linarith
  have w105544 : 0 < v₀ := lt_of_lt_of_le (by positivity) w555792
  have w236737 : 0 < v₁ := lt_of_lt_of_le (by positivity) w986913
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = u₁ ^ 3 - r * (v₁ ^ 2 + v₁ * v₀ + v₀ ^ 2) +
      w593185 γ 0 1 u₁ v₀ + w593185 γ 0 2 u₁ v₀ * (v₁ - v₀) := ⟨_, rfl⟩
  have w424931 : w650713 (w529298 r + γ) u₁ v₁ - w650713 (w529298 r + γ) u₁ v₀ =
      (v₁ - v₀) * Q := by
    have h := w149751 hγ u₁ v₀ (v₁ - v₀)
    have e1 : v₀ + (v₁ - v₀) = v₁ := by ring
    rw [e1] at h
    rw [w205150, w205150, h, hQ]
    ring
  have w159634 : |w593185 γ 0 1 u₁ v₀| ≤ w560409 γ * K ^ 7 * s ^ 30 := by
    simpa using w422631 hγ 0 1 hK1 hs1 hu₁ hv₀
  have w085405 : |w593185 γ 0 2 u₁ v₀| ≤ w560409 γ * K ^ 7 * s ^ 12 := by
    simpa using w422631 hγ 0 2 hK1 hs1 hu₁ hv₀
  have hb : |v₁ - v₀| ≤ 2 * K * s ^ 18 := by
    have h0 := abs_le.mp hv₀
    have h1 := abs_le.mp hv₁
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have w728137 : w593185 γ 0 2 u₁ v₀ * (v₁ - v₀) ≤
      w560409 γ * K ^ 7 * s ^ 12 * (2 * K * s ^ 18) := by
    calc _ ≤ |w593185 γ 0 2 u₁ v₀ * (v₁ - v₀)| := le_abs_self _
      _ = |w593185 γ 0 2 u₁ v₀| * |v₁ - v₀| := abs_mul _ _
      _ ≤ _ := mul_le_mul w085405 hb (abs_nonneg _) (by positivity)
  have hu3 : e ^ 3 * s ^ 36 ≤ u₀ ^ 3 := by
    have h0 : 0 ≤ e * s ^ 12 := by positivity
    calc e ^ 3 * s ^ 36 = (e * s ^ 12) ^ 3 := by ring
      _ ≤ u₀ ^ 3 := pow_le_pow_left₀ h0 w108206 3
  have w920957 : 0 ≤ r * (v₁ * v₀) := by positivity
  have w285666 : (2 * |K₁| + w560409 γ * K ^ 7 + w560409 γ * K ^ 7 * (2 * K)) * s ^ 30 ≤
      e ^ 3 / 2 * s ^ 36 := by
    rw [← w262441]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (e ^ 3 / 2) * s ^ 30 = e ^ 3 / 2 * (M * s ^ 30) := by ring
      _ ≤ e ^ 3 / 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = e ^ 3 / 2 * s ^ 36 := by ring
  have w164051 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have w227398 : Q ≤ -(e ^ 3 / 2 * s ^ 36) := by
    have a0 := le_abs_self (u₀ ^ 3 - r * v₀ ^ 2)
    have a1 := le_abs_self (u₁ ^ 3 - r * v₁ ^ 2)
    have a2 := le_abs_self (w593185 γ 0 1 u₁ v₀)
    rw [hQ]
    linarith
  have w489790 : e ^ 3 / 2 * s ^ 36 ≤ |Q| := by
    have := neg_le_abs Q
    linarith
  have hT := w675966 (N := 1) (L := 1) (m := 0) hH (by norm_num) hK1 le_rfl hs1
    w407711 hv₀ (by rw [abs_zero]; positivity) ha
  have e1 : u₀ + (u₁ - u₀) = u₁ := by ring
  have e2 : v₀ + 0 * (u₁ - u₀) = v₀ := by ring
  rw [e1, e2, w544949] at hT
  have hT' : |w650713 (w529298 r + γ) u₁ v₀ - w650713 (w529298 r + γ) u₀ v₀| ≤
      C * |u₁ - u₀| * s ^ 42 := by
    refine hT.trans (le_of_eq ?_)
    rw [hC]
    norm_num
  have w353514 : s ^ 27 ≤ |u₁ - u₀| * s ^ 42 := by
    calc s ^ 27 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
      _ ≤ |u₁ - u₀| * s ^ 42 := le_mul_of_one_le_left (by positivity) w350689
  have w959584 : |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by
    have hdiff : |(v₁ - v₀) * Q| ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := by
      rw [← w424931, abs_le]
      have p1 := abs_le.mp hH₁
      have p0 := abs_le.mp w004413
      have w485854 := abs_le.mp hT'
      constructor <;> linarith [p1.1, p1.2, p0.1, p0.2, w485854.1, w485854.2]
    rw [abs_mul] at hdiff
    calc |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ |v₁ - v₀| * |Q| :=
          mul_le_mul_of_nonneg_left w489790 (abs_nonneg _)
      _ ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := hdiff
      _ ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by linarith
  have hY : 0 < e ^ 3 / 2 * s ^ 36 := by positivity
  have hb' : |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := by
    rw [← le_div_iff₀ hY] at w959584
    refine w959584.trans (le_of_eq ?_)
    field_simp
  calc |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := hb'
    _ ≤ (1 + 2 * (2 + C) / e ^ 3) * |u₁ - u₀| * s ^ 6 := by gcongr; linarith

theorem w047672 {γ : ℕ → ℕ → ℝ} (hγ : w476273 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ s₃ : ℝ, 1 ≤ s₃ ∧ ∀ s u v : ℝ, s₃ ≤ s → w923736 e s u v →
      |w650713 (w529298 r + γ) u v| ≤ s ^ 27 →
      r * e ^ 2 * s ^ 36 ≤ |w593185 (w529298 r + γ) 0 1 u v| := by
  obtain ⟨K₁, hK₁⟩ := w021077 hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hcb : 0 ≤ w560409 γ := by
    unfold w560409
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|K₁| + w560409 γ * K ^ 7) / (r * e ^ 2) := ⟨_, rfl⟩
  have w795422 : 0 < r * e ^ 2 := by positivity
  have w646646 : 0 ≤ M := by rw [hM]; positivity
  have w620220 : M * (r * e ^ 2) = |K₁| + w560409 γ * K ^ 7 := by
    rw [hM]; field_simp
  refine ⟨1 + M, by linarith, fun s u v hs w046396 w107972 => ?_⟩
  obtain ⟨hs1, w940935⟩ := w950629 w646646 hs
  obtain ⟨hu, w573381⟩ := w923736.v434802 he hs1 w046396
  rw [← hK] at hu w573381
  have hφ := hK₁ s u v hs1 w046396 w107972
  obtain ⟨-, -, w961853, -⟩ := id w046396
  have htc : |w593185 γ 0 1 u v| ≤ w560409 γ * K ^ 7 * s ^ 30 := by
    simpa using w422631 hγ 0 1 hK1 hs1 hu w573381
  have w291978 : e ^ 2 * s ^ 36 ≤ v ^ 2 := by
    have h0 : 0 ≤ e * s ^ 18 := by positivity
    calc e ^ 2 * s ^ 36 = (e * s ^ 18) ^ 2 := by ring
      _ ≤ v ^ 2 := pow_le_pow_left₀ h0 w961853 2
  have w036682 : (|K₁| + w560409 γ * K ^ 7) * s ^ 30 ≤ r * e ^ 2 * s ^ 36 := by
    rw [← w620220]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (r * e ^ 2) * s ^ 30 = r * e ^ 2 * (M * s ^ 30) := by ring
      _ ≤ r * e ^ 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = r * e ^ 2 * s ^ 36 := by ring
  have w164051 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h3 : r * (e ^ 2 * s ^ 36) ≤ r * v ^ 2 := mul_le_mul_of_nonneg_left w291978 hr.le
  have heq : w593185 (w529298 r + γ) 0 1 u v =
      (u ^ 3 - r * v ^ 2) - 2 * r * v ^ 2 + w593185 γ 0 1 u v := by
    rw [w303758, w282194]
    ring
  rw [heq]
  refine le_trans ?_ (neg_le_abs _)
  have h1 := le_abs_self (u ^ 3 - r * v ^ 2)
  have h2 := le_abs_self (w593185 γ 0 1 u v)
  linarith

end w439130.v648205.w626428.w362550
