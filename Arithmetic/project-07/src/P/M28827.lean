module
public import P.M16584

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428.w362550


theorem w834135 {r e M s u v m w φ ε₁ ε₂ a b c : ℝ} (hr : 0 < r) (he : 0 < e)
    (hM : 1 ≤ M) (hrM : r ≤ M) (hs : 1 ≤ s) (hu : e * s ^ 12 ≤ u) (w573381 : e * s ^ 18 ≤ v)
    (hu' : |u| ≤ M * s ^ 12) (hv' : |v| ≤ M * s ^ 18) (hφ : |φ| ≤ M * s ^ 30)
    (h₂ : |ε₂| ≤ M * s ^ 30) (h₁ : |ε₁| ≤ M * s ^ 36) (hw : |w| ≤ M * s ^ 36)
    (hmw : |m * w| ≤ M * s ^ 42) (ha : |a| ≤ M * s ^ 24) (hb : |b| ≤ M * s ^ 18)
    (hc : |c| ≤ M * s ^ 12) (w290478 : r * v ^ 2 = u ^ 3 - φ) (hwe : w = 2 * r * v ^ 2 + ε₂)
    (w796687 : m * w = 3 * u ^ 2 * v + ε₁) (w657095 : 57 * M ^ 6 ≤ r * e ^ 7 * s ^ 6) :
    2 * r * e ^ 7 / M ^ 2 * s ^ 30 ≤
      |3 * u * v + a + (3 * u ^ 2 + b) * m + (-(3 * r * v) + c) * m ^ 2| := by
  have w646646 : 0 < M := by linarith
  have hs0 : 0 < s := by linarith
  have w627551 : M ^ 4 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have hM3 : M ^ 3 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have w016967 : s ^ 90 ≤ s ^ 96 := pow_le_pow_right₀ hs (by norm_num)
  have hd : |ε₂ - φ| ≤ 2 * M * s ^ 30 := by
    calc |ε₂ - φ| ≤ |ε₂| + |φ| := abs_sub _ _
      _ ≤ M * s ^ 30 + M * s ^ 30 := add_le_add h₂ hφ
      _ = 2 * M * s ^ 30 := by ring
  have w857782 : |12 * r * u * v ^ 3 * (ε₂ - φ)| ≤ 24 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 12 * r * |u| * |v| ^ 3 * |ε₂ - φ|
        ≤ 12 * M * (M * s ^ 12) * (M * s ^ 18) ^ 3 * (2 * M * s ^ 30) := by gcongr
      _ = 24 * M ^ 6 * s ^ 96 := by ring
  have w944431 : |3 * u * v * ε₂ ^ 2| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 3 * |u| * |v| * |ε₂| ^ 2 ≤ 3 * (M * s ^ 12) * (M * s ^ 18) * (M * s ^ 30) ^ 2 := by
          gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have w828013 : |9 * u ^ 4 * v * ε₂| ≤ 9 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 9 * |u| ^ 4 * |v| * |ε₂| ≤ 9 * (M * s ^ 12) ^ 4 * (M * s ^ 18) * (M * s ^ 30) := by
          gcongr
      _ = 9 * M ^ 6 * s ^ 96 := by ring
  have w216720 : |12 * r * u ^ 2 * v ^ 2 * ε₁| ≤ 12 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 12 * r * |u| ^ 2 * |v| ^ 2 * |ε₁|
        ≤ 12 * M * (M * s ^ 12) ^ 2 * (M * s ^ 18) ^ 2 * (M * s ^ 36) := by gcongr
      _ = 12 * M ^ 6 * s ^ 96 := by ring
  have w798747 : |3 * u ^ 2 * ε₁ * ε₂| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 3 * |u| ^ 2 * |ε₁| * |ε₂| ≤ 3 * (M * s ^ 12) ^ 2 * (M * s ^ 36) * (M * s ^ 30) := by
          gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have w240912 : |3 * r * v * ε₁ ^ 2| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 3 * r * |v| * |ε₁| ^ 2 ≤ 3 * M * (M * s ^ 18) * (M * s ^ 36) ^ 2 := by gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have w122025 : |a * w ^ 2| ≤ M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow]
    calc |a| * |w| ^ 2 ≤ (M * s ^ 24) * (M * s ^ 36) ^ 2 := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have w795835 : |b * (m * w) * w| ≤ M ^ 6 * s ^ 96 := by
    rw [abs_mul, abs_mul b]
    calc |b| * |m * w| * |w| ≤ (M * s ^ 18) * (M * s ^ 42) * (M * s ^ 36) := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have w102513 : |c * (m * w) ^ 2| ≤ M ^ 6 * s ^ 96 := by
    rw [abs_mul, abs_pow]
    calc |c| * |m * w| ^ 2 ≤ (M * s ^ 12) * (M * s ^ 42) ^ 2 := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have w137697 : 3 * r * e ^ 7 * s ^ 102 ≤ 3 * r * u ^ 4 * v ^ 3 := by
    calc 3 * r * e ^ 7 * s ^ 102 = 3 * r * (e * s ^ 12) ^ 4 * (e * s ^ 18) ^ 3 := by ring
      _ ≤ 3 * r * u ^ 4 * v ^ 3 := by gcongr
  have hsum : 57 * M ^ 6 * s ^ 96 ≤ r * e ^ 7 * s ^ 102 := by
    calc 57 * M ^ 6 * s ^ 96 ≤ r * e ^ 7 * s ^ 6 * s ^ 96 := by gcongr
      _ = r * e ^ 7 * s ^ 102 := by ring
  set p := 3 * u * v + a + (3 * u ^ 2 + b) * m + (-(3 * r * v) + c) * m ^ 2 with hp
  have hsplit : 3 * u * v * w ^ 2 + 3 * u ^ 2 * (m * w) * w - 3 * r * v * (m * w) ^ 2 =
      3 * r * u ^ 4 * v ^ 3 + (12 * r * u * v ^ 3 * (ε₂ - φ) + 3 * u * v * ε₂ ^ 2 +
        9 * u ^ 4 * v * ε₂ - 12 * r * u ^ 2 * v ^ 2 * ε₁ + 3 * u ^ 2 * ε₁ * ε₂ -
        3 * r * v * ε₁ ^ 2) := by
    rw [w796687, hwe]
    linear_combination (12 * r * u * v ^ 3) * w290478
  have w036682 : w ^ 2 * p = 3 * u * v * w ^ 2 + 3 * u ^ 2 * (m * w) * w - 3 * r * v * (m * w) ^ 2 +
      (a * w ^ 2 + b * (m * w) * w + c * (m * w) ^ 2) := by
    rw [hp]; ring
  have w800715 : 2 * r * e ^ 7 * s ^ 102 ≤ w ^ 2 * p := by
    rw [w036682, hsplit]
    linarith [neg_abs_le (12 * r * u * v ^ 3 * (ε₂ - φ)), neg_abs_le (3 * u * v * ε₂ ^ 2),
      neg_abs_le (9 * u ^ 4 * v * ε₂), le_abs_self (12 * r * u ^ 2 * v ^ 2 * ε₁),
      neg_abs_le (3 * u ^ 2 * ε₁ * ε₂), le_abs_self (3 * r * v * ε₁ ^ 2),
      neg_abs_le (a * w ^ 2), neg_abs_le (b * (m * w) * w), neg_abs_le (c * (m * w) ^ 2)]
  have w503105 : w ^ 2 ≤ M ^ 2 * s ^ 72 := by
    calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      _ ≤ (M * s ^ 36) ^ 2 := by gcongr
      _ = M ^ 2 * s ^ 72 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < s ^ 72)
  calc s ^ 72 * (2 * r * e ^ 7 * s ^ 30) = 2 * r * e ^ 7 * s ^ 102 := by ring
    _ ≤ w ^ 2 * p := w800715
    _ ≤ w ^ 2 * |p| := mul_le_mul_of_nonneg_left (le_abs_self p) (sq_nonneg w)
    _ ≤ M ^ 2 * s ^ 72 * |p| := mul_le_mul_of_nonneg_right w503105 (abs_nonneg p)
    _ = s ^ 72 * (|p| * M ^ 2) := by ring

theorem w337773 {γ : ℕ → ℕ → ℝ} (hγ : w476273 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ κ s₄ : ℝ, 0 < κ ∧ 1 ≤ s₄ ∧ ∀ s u v m : ℝ, s₄ ≤ s →
      w923736 e s u v → |w650713 (w529298 r + γ) u v| ≤ s ^ 27 →
      |w593185 (w529298 r + γ) 1 0 u v + w593185 (w529298 r + γ) 0 1 u v * m| ≤
        s ^ 33 →
      κ * s ^ 30 ≤ |w593185 (w529298 r + γ) 2 0 u v +
        w593185 (w529298 r + γ) 1 1 u v * m +
        w593185 (w529298 r + γ) 0 2 u v * m ^ 2| := by
  obtain ⟨K₁, hK₁⟩ := w021077 hγ he r
  have hK : 1 ≤ 1 + 1 / e := by have := one_div_pos.mpr he; linarith
  generalize w423438 : 1 + 1 / e = K at hK
  have hK0 : 0 ≤ K := by linarith
  have hB : 0 ≤ w560409 γ := by unfold w560409; positivity
  obtain ⟨C, hC⟩ : ∃ C, w560409 γ * K ^ 7 = C := ⟨_, rfl⟩
  have w819175 : 0 ≤ C := hC ▸ mul_nonneg hB (pow_nonneg hK0 7)
  obtain ⟨M, w357003⟩ : ∃ M, M = 1 + r + K + |K₁| + C + 2 * r * K ^ 2 + 3 * K ^ 3 := ⟨_, rfl⟩
  have hK2 : 0 ≤ 2 * r * K ^ 2 := by positivity
  have w053404 : 0 ≤ 3 * K ^ 3 := by positivity
  have habs : 0 ≤ |K₁| := abs_nonneg K₁
  have hM : 1 ≤ M := by linarith
  have w285666 : 0 ≤ 57 * M ^ 6 / (r * e ^ 7) := by positivity
  refine ⟨2 * r * e ^ 7 / M ^ 2, 1 + 57 * M ^ 6 / (r * e ^ 7), by positivity, by linarith, ?_⟩
  intro s u v m hs w046396 w107972 hp1
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨hu', hv'⟩ := w923736.v434802 he hs1 w046396
  rw [w423438] at hu' hv'
  have w075993 : |w593185 γ 1 0 u v| ≤ C * s ^ 36 := hC ▸ w422631 hγ 1 0 hK hs1 hu' hv'
  have w940575 : |w593185 γ 0 1 u v| ≤ C * s ^ 30 := hC ▸ w422631 hγ 0 1 hK hs1 hu' hv'
  have w308555 : |w593185 γ 2 0 u v| ≤ C * s ^ 24 := hC ▸ w422631 hγ 2 0 hK hs1 hu' hv'
  have w808948 : |w593185 γ 1 1 u v| ≤ C * s ^ 18 := hC ▸ w422631 hγ 1 1 hK hs1 hu' hv'
  have w531421 : |w593185 γ 0 2 u v| ≤ C * s ^ 12 := hC ▸ w422631 hγ 0 2 hK hs1 hu' hv'
  simp only [w303758, w626463, w282194,
    w506774, w776680,
    w110604] at hp1 ⊢
  generalize w593185 γ 1 0 u v = w264945 at w075993 hp1
  generalize w593185 γ 0 1 u v = w680487 at w940575 hp1
  have w687945 : s ^ 30 ≤ s ^ 36 := pow_le_pow_right₀ hs1 (by norm_num)
  have w572075 : s ^ 33 ≤ s ^ 36 := pow_le_pow_right₀ hs1 (by norm_num)
  have w859713 : s ^ 36 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
  have hφ : |u ^ 3 - r * v ^ 2| ≤ |K₁| * s ^ 30 :=
    (hK₁ s u v hs1 w046396 w107972).trans (by gcongr; exact le_abs_self K₁)
  have h₂ : |-(u ^ 3 - r * v ^ 2) - w680487| ≤ (|K₁| + C) * s ^ 30 := by
    calc |-(u ^ 3 - r * v ^ 2) - w680487| ≤ |-(u ^ 3 - r * v ^ 2)| + |w680487| := abs_sub _ _
      _ = |u ^ 3 - r * v ^ 2| + |w680487| := by rw [abs_neg]
      _ ≤ |K₁| * s ^ 30 + C * s ^ 30 := add_le_add hφ w940575
      _ = (|K₁| + C) * s ^ 30 := by ring
  have h₂' : |-(u ^ 3 - r * v ^ 2) - w680487| ≤ (|K₁| + C) * s ^ 36 :=
    h₂.trans (mul_le_mul_of_nonneg_left w687945 (by linarith))
  have h₁ : |w264945 - (3 * u ^ 2 * v + w264945 + (u ^ 3 - 3 * r * v ^ 2 + w680487) * m)| ≤
      (C + 1) * s ^ 36 := by
    calc _ ≤ |w264945| + |3 * u ^ 2 * v + w264945 + (u ^ 3 - 3 * r * v ^ 2 + w680487) * m| := abs_sub _ _
      _ ≤ C * s ^ 36 + s ^ 36 := add_le_add w075993 (hp1.trans w572075)
      _ = (C + 1) * s ^ 36 := by ring
  have h₁' : |w264945 - (3 * u ^ 2 * v + w264945 + (u ^ 3 - 3 * r * v ^ 2 + w680487) * m)| ≤
      (C + 1) * s ^ 42 := h₁.trans (mul_le_mul_of_nonneg_left w859713 (by linarith))
  have hw : |2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - w680487)| ≤
      (2 * r * K ^ 2 + |K₁| + C) * s ^ 36 := by
    calc _ ≤ |2 * r * v ^ 2| + |-(u ^ 3 - r * v ^ 2) - w680487| := abs_add_le _ _
      _ = 2 * r * |v| ^ 2 + |-(u ^ 3 - r * v ^ 2) - w680487| := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos hr, abs_two]
      _ ≤ 2 * r * (K * s ^ 18) ^ 2 + (|K₁| + C) * s ^ 36 := by gcongr
      _ = (2 * r * K ^ 2 + |K₁| + C) * s ^ 36 := by ring
  have w796687 : m * (2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - w680487)) =
      3 * u ^ 2 * v + (w264945 - (3 * u ^ 2 * v + w264945 + (u ^ 3 - 3 * r * v ^ 2 + w680487) * m)) := by
    ring
  have hmw : |m * (2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - w680487))| ≤
      (3 * K ^ 3 + C + 1) * s ^ 42 := by
    rw [w796687]
    calc _ ≤ |3 * u ^ 2 * v| +
          |w264945 - (3 * u ^ 2 * v + w264945 + (u ^ 3 - 3 * r * v ^ 2 + w680487) * m)| := abs_add_le _ _
      _ = 3 * |u| ^ 2 * |v| +
          |w264945 - (3 * u ^ 2 * v + w264945 + (u ^ 3 - 3 * r * v ^ 2 + w680487) * m)| := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 3 * (K * s ^ 12) ^ 2 * (K * s ^ 18) + (C + 1) * s ^ 42 := by gcongr
      _ = (3 * K ^ 3 + C + 1) * s ^ 42 := by ring
  have w657095 : 57 * M ^ 6 ≤ r * e ^ 7 * s ^ 6 := by
    have w940935 : s ≤ s ^ 6 := le_self_pow₀ hs1 (by norm_num)
    have w911673 : 57 * M ^ 6 / (r * e ^ 7) ≤ s ^ 6 := by linarith
    rw [div_le_iff₀ (by positivity)] at w911673
    linarith
  exact w834135 hr he hM (by linarith) hs1 w046396.1 w046396.2.2.1
    (hu'.trans (by gcongr; linarith)) (hv'.trans (by gcongr; linarith))
    (hφ.trans (by gcongr; linarith)) (h₂.trans (by gcongr; linarith))
    (h₁.trans (by gcongr; linarith)) (hw.trans (by gcongr; linarith))
    (hmw.trans (by gcongr; linarith)) (w308555.trans (by gcongr; linarith))
    (w808948.trans (by gcongr; linarith)) (w531421.trans (by gcongr; linarith)) (by ring) rfl w796687 w657095

end w439130.v648205.w626428.w362550
