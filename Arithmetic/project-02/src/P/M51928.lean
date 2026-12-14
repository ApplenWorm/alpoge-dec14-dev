import P.M19064

noncomputable section

namespace w439130.w893729.v024315.w481257

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {S : w753444 L}
  (X : Frame Ω F) (M : w289150 Ω F S)

def w231981 (hC : w325526) (y : w877358 Ω F) (g : F) : F →ₗ[Ω] Ω where
  toFun q := X.v163401 y (g * q)
  map_add' q q' := by
    rw [mul_add]
    exact (hC.w848692 Ω F X y _ _ 0).1
  map_smul' c q := by
    rw [Algebra.smul_def, mul_left_comm, (hC.w848692 Ω F X y _ 0 c).2]
    rfl

theorem w472541 (hC : w325526) (y : w877358 Ω F) (g q : F) : w231981 X hC y g q = X.v163401 y (g * q) := rfl

omit [Algebra L Ω] [w030724 Ω F] in
theorem w665908 {ρ : ℕ} (b : Valuation Ω ℝ≥0) (ν : F → ℝ≥0) {η : Fin ρ → F} {w : Fin ρ → Ω}
    (hon : w430315 b ν fun j => (w j)⁻¹ • η j) (φ : F →ₗ[Ω] Ω) (hφ : ∀ k, b (φ (η k)) ≤ b (w k)) {q : F}
    (hq : q ∈ Submodule.span Ω (Set.range η)) : b (φ q) ≤ ν q := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hq
  have hw : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hon.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hon.v558892] at h1
    exact zero_ne_one h1
  have e : ∑ k, a k • η k = ∑ k, (a k * w k) • (w k)⁻¹ • η k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw k), mul_one]
  have h := hon fun k => a k * w k
  simp only at h
  rw [e, h, ← e, map_sum]
  refine b.map_sum_le fun k _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  calc b (a k) * b (φ (η k)) ≤ b (a k) * b (w k) := mul_le_mul_of_nonneg_left (hφ k) zero_le
    _ = b (a k * w k) := (map_mul _ _ _).symm
    _ ≤ _ := Finset.le_sup (f := fun i => b (a i * w i)) (Finset.mem_univ k)

theorem w479437 (hC : w325526) {b : Valuation Ω ℝ≥0} (hF : w872074 X b M) (hb2 : b 2 = 1) {β : S.w931005}
    (hβ : β ∈ S.v259673) {c : Ω} (hc : c ≠ 0) {y y' : w877358 Ω F} (hy : M.Over y β) (hy' : M.Over y' β)
    (hres : ∀ y'' ∈ ({y, y'} : Set (w877358 Ω F)), ∀ a, y''.v494659 0 a →
      2 * c * X.v163401 y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.w224517 β)))) = y''.val a)
    (w107972 : ∀ a ∈ M.v129527 β, (∃ a' ∈ M.v129527 β, ∃ a'' ∈ M.v129527 β, a = M.par β * a' + M.par (S.w224517 β) * a'') →
      b (y.val a + y'.val a) ≤ b c)
    {η : F} {w788783 δ : Ω} (hwk : w788783 ≠ 0) (hδ : δ = 0 ∨ w788783 = c ∧ δ = 1)
    (hη : ∃ a ∈ M.v129527 β, ∃ a' ∈ M.v129527 β, w788783⁻¹ • η * M.gen X β ^ 2 - algebraMap Ω F δ =
      M.par β * a + M.par (S.w224517 β) * a') :
    b (δ - (X.v163401 y (w148658 X M β * η) + X.v163401 y' (w148658 X M β * η))) ≤ b w788783 := by
  obtain ⟨a, ha, a', ha', he⟩ := hη
  have w578394 : M.par β * a + M.par (S.w224517 β) * a' ∈ M.v129527 β := by
    have hp' : M.par (S.w224517 β) ∈ M.v129527 β := by
      rw [← M.w873980 β]
      exact hF.w265055 _
    rw [← M.w696531 hC β] at ha ha' hp' ⊢
    exact add_mem (mul_mem ((M.w696531 hC β).2 (hF.w265055 β)) ha) (mul_mem hp' ha')
  have h2 : (2 : Ω) ≠ 0 := fun h => by
    rw [h, map_zero] at hb2
    exact zero_ne_one hb2
  obtain ⟨-, hx, -, hxy⟩ := hF.node β hβ
  have hg0 := hF.w704880 β
  have w341945 : w148658 X M β * η = algebraMap Ω F w788783 *
      (algebraMap Ω F δ * (1 / (M.gen X β * M.par β * (M.par β - M.par (S.w224517 β)))) +
        (M.par β * a + M.par (S.w224517 β) * a') / (M.gen X β * M.par β * (M.par β - M.par (S.w224517 β)))) := by
    rw [← he, Algebra.smul_def, map_inv₀]
    unfold w148658
    have hw : algebraMap Ω F w788783 ≠ 0 := (map_ne_zero _).2 hwk
    field_simp
    ring
  have w573277 : ∀ y'' ∈ ({y, y'} : Set (w877358 Ω F)), M.Over y'' β →
      2 * c * X.v163401 y'' (w148658 X M β * η) = w788783 * (δ + y''.val (M.par β * a + M.par (S.w224517 β) * a')) := by
    intro y'' w417329 w330382
    have h1 := hres y'' w417329 1 (by simpa using y''.w133803 hC.w041664 1)
    have h3 := hres y'' w417329 _ (w578394.1 y'' w330382)
    rw [y''.v511997 hC] at h1
    rw [w341945, (hC.w848692 Ω F X y'' _ 0 w788783).2, (hC.w848692 Ω F X y'' _ _ 0).1,
      (hC.w848692 Ω F X y'' _ 0 δ).2]
    linear_combination w788783 * δ * h1 + w788783 * h3
  have hR := w573277 y (by simp) hy
  have hR' := w573277 y' (by simp) hy'
  have hμ := w107972 _ w578394 ⟨a, ha, a', ha', rfl⟩
  have e1 : X.v163401 y (w148658 X M β * η) = w788783 * (δ + y.val (M.par β * a + M.par (S.w224517 β) * a')) / (2 * c) := by
    rw [← hR]
    field_simp
  have e2 : X.v163401 y' (w148658 X M β * η) =
      w788783 * (δ + y'.val (M.par β * a + M.par (S.w224517 β) * a')) / (2 * c) := by
    rw [← hR']
    field_simp
  have key : δ - (X.v163401 y (w148658 X M β * η) + X.v163401 y' (w148658 X M β * η)) =
      -(w788783 * (y.val (M.par β * a + M.par (S.w224517 β) * a') + y'.val (M.par β * a + M.par (S.w224517 β) * a'))) /
        (2 * c) := by
    rw [e1, e2]
    rcases hδ with rfl | ⟨rfl, rfl⟩
    · field_simp
      ring
    · field_simp
      ring
  have hbc : 0 < b c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc)
  rw [key, map_div₀, Valuation.map_neg, map_mul, map_mul, hb2, one_mul, div_le_iff₀ hbc]
  exact mul_le_mul_of_nonneg_left hμ zero_le

end w439130.w893729.v024315.w481257
