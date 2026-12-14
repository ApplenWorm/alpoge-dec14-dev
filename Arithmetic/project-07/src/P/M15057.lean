module
public import P.M15303

public section

noncomputable section
namespace w387988.w530595

private def w871133 (R : ℝ) (z : ℂ) : ℕ := ⌊Real.log ‖z‖ + R⌋₊

private def w381371 (R θ : ℝ) (z : ℂ) : ℝ := θ * Real.exp (w871133 R z - R) / 2

private def w049990 (R θ : ℝ) (z : ℂ) : ℕ × ℕ × ℕ :=
  (w871133 R z, ⌊z.re / w381371 R θ z + 6 / θ⌋₊, ⌊z.im / w381371 R θ z + 6 / θ⌋₊)

private lemma w924702 {R : ℝ} {z : ℂ} (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    Real.exp (w871133 R z - R) ≤ ‖z‖ ∧ ‖z‖ < 3 * Real.exp (w871133 R z - R) ∧
      w871133 R z ≤ ⌊2 * R⌋₊ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  have h0 : 0 ≤ Real.log ‖z‖ + R := by linarith
  have hlo : (w871133 R z : ℝ) ≤ Real.log ‖z‖ + R := Nat.floor_le h0
  have hhi : Real.log ‖z‖ + R < w871133 R z + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, Nat.floor_le_floor (by linarith)⟩
  · calc Real.exp (w871133 R z - R) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr (by linarith)
      _ = ‖z‖ := Real.exp_log hn
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hn).symm
      _ < Real.exp (w871133 R z - R + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (w871133 R z - R) * Real.exp 1 := Real.exp_add _ _
      _ ≤ Real.exp (w871133 R z - R) * 3 := by
          gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ = 3 * Real.exp (w871133 R z - R) := mul_comm _ _

private lemma w253104 {θ E x : ℝ} (hθ : 0 < θ) (hE : 0 < E) (hx : |x| < 3 * E) :
    0 ≤ x / (θ * E / 2) + 6 / θ ∧ x / (θ * E / 2) + 6 / θ ≤ 12 / θ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have key : x / (θ * E / 2) + 6 / θ = (2 * x + 6 * E) / (θ * E) := by field_simp
  rw [key]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hθ]
  nlinarith

private lemma w310053 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| < 1 := by
  have a1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have a2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have w747348 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have w583709 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_lt]
  constructor <;> linarith

private lemma w503836 {s c x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x / s + c) (hy : 0 ≤ y / s + c)
    (h : ⌊x / s + c⌋₊ = ⌊y / s + c⌋₊) : |x - y| < s := by
  have := w310053 hx hy h
  rw [show x / s + c - (y / s + c) = (x - y) / s by ring, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

private lemma w148977 {R θ : ℝ} {z : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    (0 ≤ z.re / w381371 R θ z + 6 / θ ∧ z.re / w381371 R θ z + 6 / θ ≤ 12 / θ) ∧
      (0 ≤ z.im / w381371 R θ z + 6 / θ ∧ z.im / w381371 R θ z + 6 / θ ≤ 12 / θ) := by
  obtain ⟨-, h2, -⟩ := w924702 hz hR
  have hE := Real.exp_pos (w871133 R z - R)
  exact ⟨w253104 hθ hE ((Complex.abs_re_le_norm z).trans_lt h2),
    w253104 hθ hE ((Complex.abs_im_le_norm z).trans_lt h2)⟩

private lemma w271561 {R θ : ℝ} {z w : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (w484762 : |Real.log ‖z‖| ≤ R)
    (hw : w ≠ 0) (w447218 : |Real.log ‖w‖| ≤ R) (h : w049990 R θ z = w049990 R θ w) : ‖z - w‖ ≤ θ * ‖z‖ := by
  simp only [w049990, Prod.mk.injEq] at h
  obtain ⟨hj, w795422, w588651⟩ := h
  have w910240 : w381371 R θ w = w381371 R θ z := by simp only [w381371, hj]
  rw [w910240] at w795422 w588651
  obtain ⟨⟨w922698, -⟩, hz2, -⟩ := w148977 (R := R) hθ hz w484762
  obtain ⟨⟨hw1, -⟩, w503105, -⟩ := w148977 (R := R) hθ hw w447218
  rw [w910240] at hw1 w503105
  have hE := Real.exp_pos (w871133 R z - R)
  have hs : 0 < w381371 R θ z := by unfold w381371; positivity
  have w390426 := w503836 hs w922698 hw1 w795422
  have dim := w503836 hs hz2 w503105 w588651
  have w800715 := (w924702 hz w484762).1
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * w381371 R θ z := by rw [Complex.sub_re, Complex.sub_im]; linarith
    _ = θ * Real.exp (w871133 R z - R) := by unfold w381371; ring
    _ ≤ θ * ‖z‖ := by gcongr

theorem v205952 : v174840 := by
  intro α T f R θ M hR hθ w663229 hT hM
  classical
  have w102701 : T.image (fun a => w049990 R θ (f a)) ⊆
      Finset.range (⌊2 * R⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w713276, w463900⟩ := hT a ha
    obtain ⟨⟨-, h1⟩, -, h2⟩ := w148977 (R := R) hθ w713276 w463900
    simp only [w049990, Finset.mem_product, Finset.mem_range, Nat.lt_add_one_iff]
    exact ⟨(w924702 w713276 w463900).2.2, Nat.floor_le_floor h1, Nat.floor_le_floor h2⟩
  have hcard : T.card ≤ M * ((⌊2 * R⌋₊ + 1) * ((⌊12 / θ⌋₊ + 1) * (⌊12 / θ⌋₊ + 1))) := by
    calc T.card ≤ M * (T.image (fun a => w049990 R θ (f a))).card := by
          refine Finset.card_le_mul_card_image T M fun c _ => hM _ (Finset.filter_subset _ _) ?_
          intro a ha b hb
          obtain ⟨w404379, hac⟩ := Finset.mem_filter.mp ha
          obtain ⟨w108647, hbc⟩ := Finset.mem_filter.mp hb
          exact w271561 hθ (hT a w404379).1 (hT a w404379).2 (hT b w108647).1 (hT b w108647).2 (hac.trans hbc.symm)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card w102701).trans (by simp [Finset.card_product]))
  have hA : ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * R := by
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * R by linarith)]
  have hB : ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) ≤ 13 / θ := by
    have h1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 12 / θ by positivity)
    have e : 13 / θ = 12 / θ + 1 / θ := by ring
    linarith
  have hB0 : (0 : ℝ) ≤ ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (T.card : ℝ) ≤ M * (((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) * (((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) * ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ))) := by
        exact_mod_cast hcard
    _ ≤ M * (3 * R * (13 / θ * (13 / θ))) := by gcongr
    _ = 169 * 3 * R / θ ^ 2 * M := by ring
    _ ≤ 10 ^ 4 * R / θ ^ 2 * M := by gcongr; norm_num

end w387988.w530595
