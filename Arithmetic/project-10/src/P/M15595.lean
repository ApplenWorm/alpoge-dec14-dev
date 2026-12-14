module
public import P.M60503

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma w683449 {k : ℤ} : (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]

private lemma w462187 {x : ℤ_[p]} {n : ℕ} (hn : (p : ℤ_[p]) ^ n ∣ x)
    (hn' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn' (dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx] at hn hn'
  omega

private lemma w539978 {x : ℤ_[p]} (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    (p : ℤ_[p]) ∣ x := by
  rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  exact h

private lemma w064785 (W : WeierstrassCurve ℤ) (C : VariableChange ℤ_[p]) :
    w990196 (C • W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]), ?_⟩
  have h : (W.baseChange ℚ).baseChange ℚ_[p] =
      (W.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp only [baseChange, map_map]
    congr 1
  rw [h, map_variableChange]
  rfl

theorem w124191 : w716296 := by
  intro w247560 w819823 hAdd W p _ hΔ w159613 f hf
  obtain ⟨C, κ, hu, hκ⟩ := w819823 W p hΔ w159613
  have w870431 : (C • W.baseChange ℤ_[p]).Δ = W.Δ := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have w060483 : (C • W.baseChange ℤ_[p]).c₄ = W.c₄ := by
    simp [variableChange_c₄, hu, baseChange, map_c₄]
  have hE : ((W.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have w704700 := w247560 p _ hE _ κ (w064785 W C) hκ
  rw [← hf] at w704700
  have w874692 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ∣ W.Δ := by
    rw [w870431, w683449]
  have w535543 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).c₄ ↔ (p : ℤ) ∣ W.c₄ := by
    rw [w060483, w683449]
  by_cases hI : ∃ n, κ = .w316087 n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h₁, h₂, h₃⟩ := hκ
    have w573381 := w462187 h₁ h₂
    simp only [w594332.w514445] at w704700
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have w057951 : ¬ (p : ℤ) ∣ W.Δ := fun h ↦ h₂ (by simpa using w874692.2 h)
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h w057951, fun h ↦ absurd h w057951⟩
    · have w057951 : (p : ℤ) ∣ W.Δ := w874692.1 ((dvd_pow_self _ hn.ne').trans h₁)
      have hpc : ¬ (p : ℤ) ∣ W.c₄ := fun h ↦ h₃.resolve_left hn.ne' (w535543.2 h)
      exact ⟨fun h ↦ absurd w057951 h, fun _ _ ↦ by omega, fun _ h ↦ absurd h hpc⟩
  · push Not at hI
    have w401122 : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := by
      rw [w870431]
      exact_mod_cast hΔ
    obtain ⟨hc, hlo, hhi⟩ := hAdd p _ κ w401122 hκ hI
    have w057951 : (p : ℤ) ∣ W.Δ := w874692.1 (w539978 w401122 (by omega))
    exact ⟨fun h ↦ absurd w057951 h, fun _ h ↦ absurd (w535543.1 hc) h, fun _ _ ↦ by omega⟩

end w387988
