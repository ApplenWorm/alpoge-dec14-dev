module

public import P.M60503

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma w919382 (x : ℤ_[p]) :
    ∃ n : ℤ, x - n ∈ Ideal.span {(p : ℤ_[p]) ^ 6} :=
  ⟨PadicInt.appr x 6, by simpa using PadicInt.appr_spec 6 x⟩

private lemma w901091 {x : ℤ_[p]} {y : ℤ} {i : ℕ} (hi : i ≤ 6)
    (h : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6}) x = Ideal.Quotient.mk _ (y : ℤ_[p]))
    (hx : (p : ℤ_[p]) ^ i ∣ x) : (p : ℤ) ^ i ∣ y := by
  rw [← PadicInt.pow_p_dvd_int_iff]
  have hxy := (pow_dvd_pow _ hi).trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  simpa using dvd_sub hx hxy

private lemma w932580 {W : WeierstrassCurve ℤ}
    {r s t : ℤ_[p]} (h : w022120
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]) 1 2 3 4 6) :
    ∃ C : VariableChange ℤ, C.u = 1 ∧ (p : ℤ) ∣ (C • W).a₁ ∧ (p : ℤ) ^ 2 ∣ (C • W).a₂ ∧
      (p : ℤ) ^ 3 ∣ (C • W).a₃ ∧ (p : ℤ) ^ 4 ∣ (C • W).a₄ ∧ (p : ℤ) ^ 6 ∣ (C • W).a₆ := by
  obtain ⟨r₀, hr⟩ := w919382 r
  obtain ⟨s₀, hs⟩ := w919382 s
  obtain ⟨t₀, ht⟩ := w919382 t
  have w428092 :
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) =
      (((⟨1, r₀, s₀, t₀⟩ : VariableChange ℤ) • W).baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) := by
    simp only [baseChange, ← map_variableChange]
    congr 1
    ext
    · simp
    · exact Ideal.Quotient.eq.mpr (by simpa using hr)
    · exact Ideal.Quotient.eq.mpr (by simpa using hs)
    · exact Ideal.Quotient.eq.mpr (by simpa using ht)
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact ⟨⟨1, r₀, s₀, t₀⟩, rfl,
    by simpa using w901091 (by norm_num) (congrArg a₁ w428092) h₁,
    w901091 (by norm_num) (congrArg a₂ w428092) h₂,
    w901091 (by norm_num) (congrArg a₃ w428092) h₃,
    w901091 (by norm_num) (congrArg a₄ w428092) h₄,
    w901091 le_rfl (congrArg a₆ w428092) h₆⟩

private lemma w434492 {W : WeierstrassCurve ℤ} (h₁ : (p : ℤ) ∣ W.a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ W.a₂) (h₃ : (p : ℤ) ^ 3 ∣ W.a₃) (h₄ : (p : ℤ) ^ 4 ∣ W.a₄)
    (h₆ : (p : ℤ) ^ 6 ∣ W.a₆) :
    ∃ (W₁ : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W₁.baseChange ℚ = C • W.baseChange ℚ ∧ W.Δ = (p : ℤ) ^ 12 * W₁.Δ := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₃, hc₃⟩ := h₃
  obtain ⟨c₄, hc₄⟩ := h₄
  obtain ⟨c₆, w857313⟩ := h₆
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨Units.mk0 (p : ℚ) hp, 0, 0, 0⟩, ?_, ?_⟩
  · ext <;> simp [variableChange_def, baseChange, hc₁, hc₂, hc₃, hc₄, w857313] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, hc₁, hc₂, hc₃, hc₄, w857313]
    ring

private lemma w248073 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℤ) (hu : C.u = 1) (h₁ : (p : ℤ) ∣ (C • W).a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ (C • W).a₂) (h₃ : (p : ℤ) ^ 3 ∣ (C • W).a₃)
    (h₄ : (p : ℤ) ^ 4 ∣ (C • W).a₄) (h₆ : (p : ℤ) ^ 6 ∣ (C • W).a₆) : ¬ w588313 W := by
  obtain ⟨W₁, C₁, hW₁, hΔ₁⟩ := w434492 h₁ h₂ h₃ h₄ h₆
  have w505641 : (C • W).Δ = W.Δ := by simp [variableChange_Δ, hu]
  rw [w505641] at hΔ₁
  intro w159613
  have hle := w159613 (C₁ * C.baseChange ℚ) W₁ (by
    rw [hW₁, mul_smul, VariableChange.baseChange, baseChange, baseChange, map_variableChange])
  have w713276 : W₁.Δ ≠ 0 := by
    rintro h0
    exact hΔ (by rw [hΔ₁, h0, mul_zero])
  have hp1 : (1 : ℤ) < |(p : ℤ) ^ 12| := by
    rw [abs_of_nonneg (by positivity)]
    exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
  rw [hΔ₁, abs_mul] at hle
  exact absurd hle (not_le.2 (lt_mul_of_one_lt_left (abs_pos.2 w713276) hp1))

theorem w952817 : w706697 := by
  intro w764905 W p _ hΔ w159613
  have w874692 : (W.baseChange ℤ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  obtain ⟨W', ⟨r, s, t, rfl⟩, ⟨κ, hκ⟩ | w472461⟩ := w764905 p _ w874692
  · exact ⟨⟨1, r, s, t⟩, κ, rfl, hκ⟩
  · obtain ⟨C, hu, h₁, h₂, h₃, h₄, h₆⟩ := w932580 w472461
    exact absurd w159613 (w248073 hΔ C hu h₁ h₂ h₃ h₄ h₆)

end w387988
