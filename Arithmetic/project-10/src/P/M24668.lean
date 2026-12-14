module
public import P.M58766

@[expose] public section

namespace w387988.w007212

variable {p : ℕ} [Fact p.Prime]

private lemma w552475 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma w531441 {x : ℤ_[p]} (hx : x ≠ 0) :
    (p : ℤ_[p]) ∣ x ↔ 1 ≤ x.valuation := by
  rw [← w552475 hx, pow_one]

theorem w763827 : w126305 := by
  intro hAdd w006783 w695771 p _ hp W κ hΔ hW
  have hdvd := w552475 hΔ
  have w864532 := w531441 hΔ
  match κ, hW with
  | .w316087 n, ⟨hn, hn', hc⟩ =>
    have w573381 : W.Δ.valuation = n := by
      rw [hdvd] at hn hn'
      omega
    refine ⟨fun ⟨h4, h12⟩ => ?_, fun h => ?_, fun h _ => ?_, fun h hc₄ => ?_⟩
    · rcases hc with rfl | hc
      · rw [hdvd] at h12
        omega
      · exact hc (dvd_trans (dvd_pow_self _ (by norm_num)) h4)
    · rw [w864532] at h
      simp only [w594332.w514445]
      omega
    · rw [w864532] at h
      simp only [w594332.w514445]
      omega
    · rw [w864532] at h
      rcases hc with rfl | hc
      · omega
      · exact absurd hc₄ hc
  | .w401001 (n + 1), ⟨w230038, w330024⟩ =>
    obtain ⟨hc₄, w573381⟩ := w006783 p hp W (n + 1) (by omega) hΔ w230038 w330024
    have h3 := (w695771 p W (n + 1) (by omega) w230038).2.2 (by omega)
    refine ⟨fun ⟨h4, _⟩ => h3 (dvd_trans (pow_dvd_pow _ (by norm_num)) h4), fun h => ?_,
      fun _ h => absurd hc₄ h, fun _ _ => ?_⟩
    · rw [w864532] at h
      omega
    · simp only [w594332.w514445]
      omega
  | .w401001 0, hW => ?_
  | .w795114, hW => ?_
  | .w832021, hW => ?_
  | .w312668, hW => ?_
  | .w164508, hW => ?_
  | .w254273, hW => ?_
  | .w977806, hW => ?_
  all_goals
    obtain ⟨hc₄, w573381⟩ := hAdd p hp W _ (by simp) (by simp) hΔ hW
    simp only [w594332.w514445] at w573381 ⊢
    refine ⟨fun ⟨_, h12⟩ => ?_, fun h => ?_, fun _ h => absurd hc₄ h, fun _ _ => by omega⟩
    · rw [hdvd] at h12
      omega
    · rw [w864532] at h
      omega

end w387988.w007212
