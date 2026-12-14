module

public import P.M46548

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem w704769 (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem w212021 (a₁ a₂ : ZMod p) (h : a₁ ^ 2 + 4 * a₂ = 0) :
    ∃ s : ZMod p, a₁ + 2 * s = 0 ∧ a₂ - s * a₁ - s ^ 2 = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨a₂, ?_⟩
    decide +revert
  · have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    refine ⟨-a₁ / 2, by field_simp; ring, ?_⟩
    field_simp
    linear_combination h

private theorem w707265 (W : WeierstrassCurve ℤ_[p]) (hb : (p : ℤ_[p]) ∣ W.b₂) :
    ∃ s : ℤ_[p], (p : ℤ_[p]) ∣ W.a₁ + 2 * s ∧ (p : ℤ_[p]) ∣ W.a₂ - s * W.a₁ - s ^ 2 := by
  rw [w704769] at hb
  obtain ⟨σ, h₁, h₂⟩ := w212021 (PadicInt.toZMod W.a₁) (PadicInt.toZMod W.a₂)
    (by simpa [b₂, map_ofNat] using hb)
  refine ⟨(σ.val : ℤ_[p]), ?_, ?_⟩ <;> simpa [w704769, map_ofNat]

private noncomputable def w381272 (s : ℤ_[p]) : VariableChange ℤ_[p] := ⟨1, 0, s, 0⟩

section w065918

variable (W : WeierstrassCurve ℤ_[p]) (s : ℤ_[p])

private theorem w671206 : (w381272 s • W).a₁ = W.a₁ + 2 * s := by
  simp [w381272, variableChange_def]

private theorem w442453 : (w381272 s • W).a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by
  simp [w381272, variableChange_def]

private theorem w458310 : (w381272 s • W).a₃ = W.a₃ := by
  simp [w381272, variableChange_def]

private theorem w562972 : (w381272 s • W).a₄ = W.a₄ - s * W.a₃ := by
  simp [w381272, variableChange_def]

private theorem w974373 : (w381272 s • W).a₆ = W.a₆ := by
  simp [w381272, variableChange_def]

private theorem w028085 : (w381272 s • W).b₂ = W.b₂ := by
  simp [w381272, variableChange_b₂]

private theorem w837248 : (w381272 s • W).b₆ = W.b₆ := by
  simp [w381272, variableChange_b₆]

private theorem w366138 : (w381272 s • W).b₈ = W.b₈ := by
  simp [w381272, variableChange_b₈]

private theorem w064590 (h : w233671 W) : w233671 (w381272 s • W) := by
  obtain ⟨h₃, h₄, h₆, hb⟩ := h
  rw [w233671, w458310, w562972, w974373, w028085]
  exact ⟨h₃, dvd_sub h₄ (dvd_mul_of_dvd_right h₃ s), h₆, hb⟩

end w065918

private theorem w173732 {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ : ℕ}
    (h : w022120 W i₁ i₂ i₃ i₄ i₆) (h₁ : 1 ≤ i₁) (h₂ : 1 ≤ i₂) (h₃ : 1 ≤ i₃)
    (h₄ : 1 ≤ i₄) (h₆ : 1 ≤ i₆) : w022120 W 1 1 1 1 1 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem w941035 (W : WeierstrassCurve ℤ_[p])
    (h : w233671 W) : ∃ s : ℤ_[p], w022120 (w381272 s • W) 1 1 1 1 1 := by
  obtain ⟨s, h₁, h₂⟩ := w707265 W h.2.2.2
  obtain ⟨h₃, h₄, h₆, -⟩ := w064590 W s h
  refine ⟨s, ?_⟩
  simp only [w022120, pow_one, w671206, w442453]
  exact ⟨h₁, h₂, h₃, h₄, h₆⟩

theorem w275325 : w591680 := by
  intro p _ W κ hW hκ
  cases κ with
  | w316087 n => exact absurd rfl (hκ n)
  | w795114 | w832021 | w312668 =>
    obtain ⟨s, hs⟩ := w941035 W hW.1
    refine ⟨w381272 s, hs, ?_⟩
    simp only [w727919, w974373, w837248, w366138] at hW ⊢
    exact ⟨w064590 W s hW.1, hW.2⟩
  | w401001 n =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    cases n with
    | zero => exact w173732 hW.1 le_rfl le_rfl (by omega) (by omega) (by omega)
    | succ n =>
      exact w173732 hW.1.1 le_rfl le_rfl (by omega) (by omega) (by omega)
  | w164508 | w254273 | w977806 =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    exact w173732 hW.1 le_rfl (by omega) (by omega) (by omega) (by omega)

end w387988
