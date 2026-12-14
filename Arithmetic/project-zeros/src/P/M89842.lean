module

public import P.M86898
public import P.M68858
public import P.M52142
public import P.M02665

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w210281 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 (E.A • w392675 F 0)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := w732033.w033271 (L := L) hH
  obtain ⟨c₂, h₂⟩ := w732033.w876666 (L := L)
  refine ⟨max (max c₁ c₂) (k + 3), fun E hE F => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w530396 : E.v364617 (k + 3) := hE.mono (le_max_right _ _)
  have hip := h₁ E w371426 F
  have hb := h₂ E w463963 F
  have hg := w732033.w221292 F
  obtain ⟨hcR, hZT, -⟩ := w530396
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have he0 : 0 ≤ E.sc.e := E.sc.w126749.le
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have w813904 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  have w195375 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ w857782) w813904
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [w541013.A]
    exact Real.coe_toNNReal _ (by positivity)
  have w921895 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hγ : F.γ = (E.A : ℝ) * w979548 F.m' (E.w740982 F.v) (F.e 0) := by
    rw [hg]; field_simp
  have w650637 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega)) hZT
  have w251178 : E.sc.e * E.sc.T ^ (k + 3) ≤ 1 := by
    have h1 : E.sc.T ^ (k + 3) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 hcR
    have h2 : E.sc.e * E.sc.T ^ E.w229224 ≤ 1 := by
      have w337249 : 0 < E.sc.T ^ E.w229224 := by positivity
      calc E.sc.e * E.sc.T ^ E.w229224 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ E.w229224 :=
            mul_le_mul_of_nonneg_right he w337249.le
        _ = 1 := inv_mul_cancel₀ w337249.ne'
    exact le_trans (mul_le_mul_of_nonneg_left h1 he0) h2
  have w036682 : E.Z * E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have w806963 : 0 < E.Z ^ k := by positivity
    have h3 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := pow_le_pow_left₀ (by linarith) w650637 _
    rw [inv_eq_one_div, le_div_iff₀ w806963]
    calc E.Z * E.sc.e * E.sc.T ^ 2 * E.Z ^ k = E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = E.sc.e * E.sc.T ^ (k + 3) := by ring
      _ ≤ 1 := w251178
  have w032394 : (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2) = E.g.β * (E.Z * E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left w036682 (by linarith)
  have w800715 : w979548 F.m' (E.w740982 F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2 ≤ w530770 F.B (w392675 F 0) := by
    have := (abs_le.1 hip).1
    linarith
  have hmul : (E.A : ℝ) * (w979548 F.m' (E.w740982 F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2) ≤
      (E.A : ℝ) * w530770 F.B (w392675 F 0) := mul_le_mul_of_nonneg_left w800715 w921895.le
  rw [hγ]
  nlinarith [hmul, hb, w032394]

end w920300.w541013.w346616

end
