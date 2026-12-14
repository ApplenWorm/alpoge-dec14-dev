import P.M02337
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
namespace w341306.w776185

section
variable {E ι : Type} [AddCommGroup E] [Module ℂ E] {s : Finset ι} {e : ι → E}

theorem v191352.w236842 {a : ι → ℂ} {F : E} {r : ℝ} (h : F = ∑ α ∈ s, a α • e α ∧ r = ∑ α ∈ s, ‖a α‖) (L : E →ₗ[ℂ] ℂ) {C : ℝ}
    (hC : ∀ α ∈ s, ‖L (e α)‖ ≤ C) : ‖L F‖ ≤ C * r := by
  rw [h.1, h.2, map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun α m => ?_
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC α m) (norm_nonneg _)

theorem v191352.w464246 {a : ℂ → ι → ℂ} {F : ℂ → E} {t₀ : ℂ} (ha : ∀ α, AnalyticAt ℂ (fun t => a t α) t₀) (h : ∀ᶠ t in 𝓝 t₀, F t = ∑ α ∈ s, a t α • e α)
    (L : ℂ → E →ₗ[ℂ] ℂ) (hL : ∀ α, AnalyticAt ℂ (fun t => L t (e α)) t₀) : AnalyticAt ℂ (fun t => L t (F t)) t₀ := by
  refine (Finset.analyticAt_fun_sum s fun α _ => (ha α).mul (hL α)).congr (h.mono fun t ht => ?_)
  show ∑ α ∈ s, a t α * L t (e α) = L t (F t)
  rw [ht, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem v191352.all (s : Finset ι) (e : ι → E) (co : E → ι → ℂ) (H : E → Prop) (sz : E → ℝ)
    (h : ∀ F, H F → F = ∑ α ∈ s, co F α • e α ∧ sz F = ∑ α ∈ s, ‖co F α‖)
    (B₀ : E →ₗ[ℂ] ℂ) (B₁ : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (B₂ : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] ℂ) : (∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ξ, H ζ → H ξ →
      ‖B₀ ξ‖ ≤ C * sz ξ ∧ ‖B₁ ζ ξ‖ ≤ C * sz ζ * sz ξ ∧ ‖B₂ ζ ζ ξ‖ ≤ C * sz ζ ^ 2 * sz ξ) ∧
    ∀ (ζ ξ : ℂ → E) (t₀ : ℂ), ((∀ α, AnalyticAt ℂ (fun t => co (ζ t) α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, H (ζ t)) →
      ((∀ α, AnalyticAt ℂ (fun t => co (ξ t) α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, H (ξ t)) →
      AnalyticAt ℂ (fun t => B₀ (ξ t) + B₁ (ζ t) (ξ t) + B₂ (ζ t) (ζ t) (ξ t)) t₀ := by
  constructor
  · obtain ⟨M, hM⟩ := ((s.finite_toSet.prod (s.finite_toSet.prod s.finite_toSet)).image fun q =>
      max ‖B₀ (e q.2.2)‖ (max ‖B₁ (e q.2.1) (e q.2.2)‖ ‖B₂ (e q.1) (e q.2.1) (e q.2.2)‖)).bddAbove
    have b : ∀ α ∈ s, ∀ β ∈ s, ∀ γ ∈ s, ‖B₀ (e γ)‖ ≤ max M 0 ∧ ‖B₁ (e β) (e γ)‖ ≤ max M 0 ∧ ‖B₂ (e α) (e β) (e γ)‖ ≤ max M 0 :=
      fun α h1 β h2 γ h3 => by
        simpa only [max_le_iff] using (hM ⟨(α, β, γ), ⟨h1, h2, h3⟩, rfl⟩).trans (le_max_left M 0)
    refine ⟨max M 0, le_max_right _ _, fun ζ ξ h1 h2 => ⟨v191352.w236842 (h ξ h2) B₀ fun γ m => (b γ m γ m γ m).1,
      v191352.w236842 (h ξ h2) (B₁ ζ) fun γ m => v191352.w236842 (h ζ h1) (B₁.flip (e γ)) fun β m' => (b β m' β m' γ m).2.1, ?_⟩⟩
    rw [sq, ← mul_assoc]
    exact v191352.w236842 (h ξ h2) (B₂ ζ ζ) fun γ m => v191352.w236842 (h ζ h1) ((B₂ ζ).flip (e γ)) fun β m' =>
      v191352.w236842 (h ζ h1) ((B₂.flip (e β)).flip (e γ)) fun α m'' => (b α m'' β m' γ m).2.2
  intro ζ ξ t₀ h1 h2
  have a1 := v191352.w464246 h1.1 (h1.2.mono fun t w => (h _ w).1)
  have a2 := v191352.w464246 h2.1 (h2.2.mono fun t w => (h _ w).1)
  exact ((a2 (fun _ => B₀) fun _ => analyticAt_const).add
    (a2 (fun t => B₁ (ζ t)) fun γ => a1 (fun _ => B₁.flip (e γ)) fun _ => analyticAt_const)).add
    (a2 (fun t => B₂ (ζ t) (ζ t)) fun γ => a1 (fun t => (B₂ (ζ t)).flip (e γ)) fun β =>
      a1 (fun _ => (B₂.flip (e β)).flip (e γ)) fun _ => analyticAt_const)
end

theorem w242276 : w064238 → v330102 := by
  intro sl n d B₀ B₁ B₂
  obtain ⟨s, -, hs⟩ := (sl n d).2.1
  exact v191352.all s (fun α => monomial α (1 : ℂ)) (fun F α => F.coeff α) (fun F => F.IsHomogeneous d) size hs B₀ B₁ B₂

end w341306.w776185
