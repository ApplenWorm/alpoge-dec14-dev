module

public import P.M26907
public import P.M95856
public import P.M23249
public import P.M80433
public import P.M57494
public import P.M60014
public import P.M92226
public import P.M98730

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w497097.v075138 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      (∀ p : R.supp, ∀ b : Fin w231743.I,
        (R.L' p).w727536 w231743.a₀ (fun k : {k : R.w558414 // R.w600635 k = b} => R.S k.1) w231743.sc.n ⌈w231743.x ^ (a + 3)⌉₊) ∧
      (∀ (p : R.supp) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
          R.S k ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (w231743.w246276 : ℝ) / 2) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
          R.S k ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ w231743.sc.n) ∧
      (∀ k, w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 (w342988 w231743.a₀ (R.S k))) ∧
      w668408 w231743.w R.sc' w231743.w246276 w231743.q ∧ w668408 w231743.w R.sc' w231743.w246276 R.q' ∧
      (∀ p : R.supp, (R.L' p).w450967 w231743.w246276 w231743.w246276 w231743.q ∧ (R.L' p).v886155 w231743.w246276 (w231743.w246276 / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((w231743.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.w002556, (R.L' p).w450967 w231743.sc.n R.r' w231743.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).v886155 w231743.w246276 w231743.sc.n R.q') ∧
      (Fintype.card w231743.w.D : ℝ) * R.q' ≤ R.sc'.τ * w231743.q / 32 ∧
      (Fintype.card R.w558414 : ℝ) ≤ R.Z ∧ R.w141361 ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := w117123.flat (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w117123.v718188 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := w117123.w050328 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := w117123.v620471 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w319233, h₅⟩ := w117123.v632250 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := w117123.w852761 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max w319233 c₆)))), fun w402844 hc w908345 w066321 c B => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc₁, hc₂, hc₃, hc₄, w462591, w857313⟩ := hc
  obtain ⟨x₁, g₁⟩ := h₁ w402844 hc₁ w908345 w066321 c B
  obtain ⟨x₂, g₂⟩ := h₂ w402844 hc₂ w908345 w066321 c B
  obtain ⟨x₃, g₃⟩ := h₃ w402844 hc₃ w908345 w066321 c B
  obtain ⟨x₄, g₄⟩ := h₄ w402844 hc₄ w908345 w066321 c B
  obtain ⟨x₅, w715606⟩ := h₅ w402844 w462591 w908345 w066321 c B
  obtain ⟨x₆, w614427⟩ := h₆ w402844 w857313 w908345 w066321 c B
  refine ⟨max x₁ (max x₂ (max x₃ (max x₄ (max x₅ x₆)))), fun w231743 R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx₁, hx₂, hx₃, w198760, w694310, w160290⟩ := hx
  have f := g₁ w231743 R hx₁
  obtain ⟨o₁, o₂⟩ := g₂ w231743 R hx₂
  have t := g₃ w231743 R hx₃
  obtain ⟨a₁, a₂, a₃⟩ := g₄ w231743 R w198760
  obtain ⟨s₁, s₂, s₃⟩ := w715606 w231743 R w694310
  obtain ⟨k₁, k₂⟩ := w614427 w231743 R w160290
  exact ⟨f, o₁, o₂, t, a₁, a₂, s₁, s₂, s₃, a₃, k₁, k₂⟩

end w920300
