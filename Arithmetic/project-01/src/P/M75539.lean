import P.M20449
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex
open Matrix hiding vec
open scoped ContDiff
open w341306 w341306.w776185

namespace w675311.w776185
namespace w632733
variable {n : ℕ} {Y Z Y₀ Z₀ : w990568 n}

theorem w507125 {Φ : Z₀.M ≃ₜ Z.M} {c : w289150 n Z.M} {x : Z₀.M} : x ∈ (v037707 Φ c).source ↔ Φ x ∈ c.source := by
  simp [v037707]
theorem w237927 (Φ : Z₀.M ≃ₜ Z.M) (c : w289150 n Z.M) (x : Z₀.M) : v037707 Φ c x = c (Φ x) := rfl
theorem up {π : Y.M → Z.M} {π₀ : Y₀.M → Z₀.M} {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} (h : ∀ y, π (Ψ y) = Φ (π₀ y))
    {c' : w289150 n Y.M} {c : w289150 n Z.M} (u : w938593 π c' c) : w938593 π₀ (v037707 Ψ c') (v037707 Φ c) := fun y hy => by
  have := u _ (w507125.1 hy)
  rw [h] at this
  exact ⟨w507125.2 this.1, this.2⟩
theorem w686894 (C : w875126) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (w321856 : v372544 a Z Γ Y π Ω)
    {c' : w289150 n Y.M} {c : w289150 n Z.M} (u : w938593 π c' c) {z : E n} (hz : z ∈ c'.target) : w646849 Y.g c' z = w646849 Z.g c z := by
  obtain ⟨-, e, t, -⟩ := ((C n a Z Γ Y π Ω w321856).2.2.2.1 c' c u).2.1 z hz
  unfold w646849
  rw [w321856.g, e, t]
theorem w250974 (C : w875126) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (w321856 : v372544 a Z Γ Y π Ω)
    {c' : w289150 n Y.M} {c : w289150 n Z.M} (u : w938593 π c' c) {y : Y.M} (hy : y ∈ c'.source) {θ : E n → Fin n → ℂ}
    (p : w693941 (w646849 Z.g c) θ (c (π y))) : w693941 (w646849 Y.g c') θ (c' y) := by
  rw [← (u y hy).2] at p
  unfold w693941 at p ⊢
  filter_upwards [p, c'.open_target.mem_nhds (c'.map_source hy)] with z w044465 hz
  rw [w686894 C w321856 u hz]
  exact w044465

theorem w990904 (C : w875126) : w717908 := by
  intro n a Z Γ Y π Ω w321856 Z₀ Γ₀ Y₀ π₀ Ω₀ Φ Ψ w156860 h
  obtain ⟨-, -, ex, L, -⟩ := C n a Z Γ Y π Ω w321856
  obtain ⟨-, -, w070162, L₀, -⟩ := C n a Z₀ Γ₀ Y₀ π₀ Ω₀ w156860
  refine ⟨fun b z => (L₀ _ _ (up h (w321856.w667821 z))).1 (b (π z)), fun ⟨η, hη⟩ => ⟨η ∘ π₀, fun y => ?_⟩, fun μ μ₀ l y => ?_⟩
  · obtain ⟨c₀, c, w930615, θ, ψ, h₀, h₁, m₀, m₁, p₀, p₁, ev⟩ := hη (π₀ y)
    rw [← h] at m₁ p₁
    obtain ⟨w870404, n₀, u₀⟩ := w070162 c₀ y m₀
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) m₁
    refine ⟨w870404, c', w930615, θ, ψ, (L₀ _ _ u₀).1 h₀, (L _ _ u₁).1 h₁, n₀, n₁, w250974 C w156860 u₀ n₀ p₀, w250974 C w321856 u₁ n₁ p₁, ?_⟩
    rw [← (u₀ y n₀).2] at ev
    have nb := w870404.open_target.mem_nhds (w870404.map_source n₀)
    have t : Tendsto (fun z => Ψ (w870404.symm z)) (𝓝 (w870404 y)) (𝓝 (Ψ y)) :=
      (Ψ.continuous.tendsto y).comp (w870404.tendsto_symm n₀)
    have e : (v037707 Ψ c' ∘ w870404.symm) =ᶠ[𝓝 (w870404 y)] (v037707 Φ c ∘ c₀.symm) := by
      filter_upwards [nb, t.eventually (c'.open_source.mem_nhds n₁)] with z hz hz'
      change c' (Ψ (w870404.symm z)) = c (Φ (c₀.symm z))
      rw [(u₁ _ hz').2, h, ((L₀ _ _ u₀).2.1 z hz).2.1]
    filter_upwards [ev, nb, e.eventuallyEq_nhds] with z ⟨s, q⟩ hz w337609
    obtain ⟨-, e1, e2, -⟩ := (L₀ _ _ u₀).2.1 z hz
    have w694113 : w959177 (η ∘ π₀) w870404 z = w959177 η c₀ z := by
      unfold w959177
      rw [Function.comp_apply, e1, e2]
    have w033666 : c' (Ψ (w870404.symm z)) = c (Φ (c₀.symm z)) := w337609.self_of_nhds
    have w574061 : v159054 w870404 (v037707 Ψ c') z = v159054 c₀ (v037707 Φ c) z := w337609.fderiv_eq
    rw [w694113, w033666, w574061]
    exact ⟨s, q⟩
  · obtain ⟨c, W, l₁, l₀⟩ := l (π₀ y)
    rw [← h] at l₁
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) l₁.2.1
    exact ⟨c', W, (L _ _ u₁).2.2 μ W _ n₁ l₁, (L₀ _ _ (up h u₁)).2.2 μ₀ W y (w507125.2 n₁) l₀⟩
end w632733

theorem w788486 : v285448 → w875126 → w717908 := fun _ C => w632733.w990904 C

end w675311.w776185
