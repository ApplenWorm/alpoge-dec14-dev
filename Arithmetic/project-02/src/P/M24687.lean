import P.M18473
noncomputable section
namespace w439130.w618655
open scoped Classical

namespace w160567
variable {P : Type} [v074912 P] {V : P → Type}

theorem w471473 {f g : ∀ π, v359570 (V π) → ℝ} (h : v174850 V f) (e : ∀ π τ, g π τ = f π τ) : v174850 V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem v541608 {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem w722734 {f a b : ∀ π, v359570 (V π) → ℝ} (h₁ : v037641 V a) (h₂ : v037641 V b) (hb : ∀ π τ, b π τ ≠ 0)
    (e : ∀ π τ, f π τ = a π τ / b π τ) : v174850 V f := by
  obtain ⟨I, S, hS, w986238⟩ := h₁
  obtain ⟨J, T, hT, w779527⟩ := h₂
  refine ⟨I, J, S, T, hS, hT, fun π τ => ⟨fun h0 => hb π τ ?_, by rw [e, w986238, w779527]⟩⟩
  rw [w779527, h0]
  simp

theorem w620569 {f : ∀ π, v359570 (V π) → ℝ} (h : v174850 V f) : ∃ a b : ∀ π, v359570 (V π) → ℝ, v037641 V a ∧ v037641 V b ∧
    (∀ π τ, 0 < b π τ) ∧ ∀ π τ, f π τ = a π τ / b π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  refine ⟨fun π τ => ⨆ i, τ.v (S π τ i), fun π τ => ⨆ j, τ.v (T π τ j), ⟨I, S, hS, fun _ _ => rfl⟩,
    ⟨J, T, hT, fun _ _ => rfl⟩, fun π τ => ?_, fun π τ => (e π τ).2⟩
  have := hT.1.1 π
  exact w793389 τ.v _ (e π τ).1

theorem w734026 {f : ∀ π, v359570 (V π) → ℝ} (h : v174850 V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨a, b, h₁, -, hb, e⟩ := w620569 h
  rw [e]
  exact div_nonneg (h₁.v479103 π τ) (hb π τ).le

theorem w706003 (ha : w983855) {P' : Type} [v074912 P'] {ρ : P' → P} {f : ∀ π, v359570 (V π) → ℝ} (h : v174850 V f)
    (t : w733139 ρ) : v174850 (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := w620569 h
  exact w722734 (v037641.pull ha h₁ t) (v037641.pull ha h₂ t) (fun π τ => (hb _ τ).ne') fun π τ => e _ τ

theorem w459898 (ha : w983855) {f g : ∀ π, v359570 (V π) → ℝ} (hf : v174850 V f) (hg : v174850 V g) :
    v174850 V fun π τ => f π τ * g π τ := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := w620569 hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := w620569 hg
  refine w722734 (v037641.mul ha h₁ h₃) (v037641.mul ha h₂ h₄) (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', div_mul_div_comm]

theorem w797668 (ha : w983855) {f : ∀ π, v359570 (V π) → ℝ} (hf : v174850 V f) : v174850 V fun π τ => (f π τ)⁻¹ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := hf
  have hA : v037641 V fun π τ => ⨆ i, τ.v (S π τ i) := ⟨I, S, hS, fun _ _ => rfl⟩
  have hB : v037641 V fun π τ => ⨆ j, τ.v (T π τ j) := ⟨J, T, hT, fun _ _ => rfl⟩
  refine w722734 (v037641.mul ha hB (v037641.v784864 ha (ha.ite hS ha.zero ha.one)))
    (v037641.max ha hA (v037641.v784864 ha (ha.ite hS ha.one ha.zero))) (fun π τ => ?_) fun π τ => ?_
  · have := hS.1.1 π
    by_cases h0 : S π τ = 0
    · rw [if_pos h0, τ.v.map_one]
      exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
    · rw [if_neg h0, τ.v.map_zero]
      exact (lt_of_lt_of_le (w793389 τ.v _ h0) (le_max_left _ _)).ne'
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2]
    by_cases h0 : S π τ = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, τ.v.map_one, τ.v.map_zero, mul_one,
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _), inv_div]

theorem w277453 (ha : w983855) {f g : ∀ π, v359570 (V π) → ℝ} (hf : v174850 V f) (hg : v174850 V g) :
    v174850 V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := w620569 hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := w620569 hg
  refine w722734 (v037641.max ha (v037641.mul ha h₁ h₄) (v037641.mul ha h₃ h₂)) (v037641.mul ha h₂ h₄)
    (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', ← max_div_div_right (mul_pos (hb π τ) (hd π τ)).le, mul_div_mul_right _ _ (hd π τ).ne',
    mul_comm (b π τ) (d π τ), mul_div_mul_right _ _ (hb π τ).ne']

theorem w047133 (ha : w983855) {I : P → Type} {F : ∀ π, v359570 (V π) → I π → ℝ} (hI : w133511 I)
    (hF : v174850 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    v174850 V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := w620569 hF
  refine w722734 (v037641.v227210 ha (F := fun π τ i => a ⟨π, i⟩ τ) hI h₁ s)
    (v037641.v227210 ha (F := fun π τ i => b ⟨π, i⟩ τ) hI h₂ s)
    (fun π τ => (Finset.prod_pos fun i _ => hb ⟨π, i⟩ τ).ne') fun π τ => ?_
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => e ⟨π, i⟩ τ

end w160567
end w439130.w618655
