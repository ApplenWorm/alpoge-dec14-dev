module
public import P.M36371
import P.M06244
import P.M63911
import P.M50149
import P.M48801

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex Filter Topology

private lemma w992751 {g M : ℕ} (hM : 0 < M) (σ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    w304546 M σ z ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M) =
      w365219 σ 0 0 z := by
  rw [w824486]
  have h0 : w927379 M (fun _ : Fin g => (⟨0, hM⟩ : Fin M)) = 0 := by
    funext j; simp [w927379]
  simp only [h0]

theorem w041077 (hL : w235713)
    (hS : w982179) : w305893 := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂, by positivity, fun M hM w157548 γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨-, rfl⟩ := hL' M hM (dvd_trans ⟨2 * K₂, by ring⟩ w157548) γ hγ hcong τ hτ A h hθ
  have w387330 : w823174 K₂ γ := fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K₁, by ring⟩ w157548)) (hcong i j)
  have w889174 : 2 ∣ M := dvd_trans ⟨K₁ * K₂, by ring⟩ w157548
  have hsq := hS' γ hγ w387330 τ hτ
  have hτ' : w137641 (w004090 γ τ) := (w998996 g γ hγ τ hτ).2.1
  set P := (w105714 γ τ)⁻¹ᵀ with hP
  set d := (w105714 γ τ).det with hd
  set E : (Fin g → ℂ) → ℂ := fun z => exp (2 * Real.pi * I * (z ⬝ᵥ
    ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * P) *ᵥ z)) with hE
  set c₀ : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) with hc₀
  have w450000 : ∀ z, (h z ^ 2 - d * E z) * w365219 τ 0 0 z ^ 2 = 0 := by
    intro z
    have e := hθ z c₀
    rw [hc₀, w992751, w992751] at e
    have e2 := hsq z
    rw [e] at e2
    simp only [hE]
    linear_combination e2
  obtain ⟨c₁, hc₁⟩ := w987760 g M w889174 hM τ hτ
  set Φ : (Fin g → ℂ) → ℂ := fun z => w304546 M (w004090 γ τ) (P *ᵥ z) c₁ ^ 2 -
    d * E z * w304546 M τ z c₁ ^ 2 with hΦ
  have w898684 : ∀ z, Φ z * w365219 τ 0 0 z ^ 2 = 0 := by
    intro z
    simp only [hΦ]
    rw [hθ z c₁]
    linear_combination w304546 M τ z c₁ ^ 2 * w450000 z
  have w140745 : Continuous Φ := by
    have h1 : Continuous fun w => w304546 M (w004090 γ τ) w c₁ :=
      continuousOn_univ.mp (w459582 g M _ hτ' c₁).continuousOn
    have h2 : Continuous fun w => w304546 M τ w c₁ :=
      continuousOn_univ.mp (w459582 g M _ hτ c₁).continuousOn
    have h3 : Continuous E := by
      simp only [hE]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
    exact ((h1.comp (continuous_const.matrix_mulVec continuous_id)).pow 2).sub
      ((continuous_const.mul h3).mul (h2.pow 2))
  have w450980 : ∃ᶠ z in 𝓝 (0 : Fin g → ℂ), w365219 τ 0 0 z ≠ 0 := by
    by_contra w713276
    rw [Filter.not_frequently] at w713276
    have w000881 : (fun z => w304546 M τ z c₀) =ᶠ[𝓝 0] 0 :=
      w713276.mono fun z hz => by simpa [hc₀, w992751] using hz
    have w579418 := (w459582 g M τ hτ c₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) w000881
    obtain ⟨z, hz⟩ := w982218 g M τ hτ c₀
    exact hz (w579418 (Set.mem_univ z))
  have w120671 : Φ 0 = 0 := by
    by_contra w713276
    have w000881 : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), Φ z ≠ 0 := w140745.continuousAt.eventually_ne w713276
    obtain ⟨z, hz₁, hz₂⟩ := (w450980.and_eventually w000881).exists
    exact mul_ne_zero hz₂ (pow_ne_zero 2 hz₁) (w898684 z)
  have w076856 : E 0 = 1 := by simp [hE]
  have e1 := hθ 0 c₁
  rw [mulVec_zero] at e1
  simp only [hΦ, w076856, mulVec_zero, mul_one] at w120671
  have w431313 : w304546 M τ 0 c₁ ≠ 0 := hc₁
  have key : (h 0 ^ 2 - d) * w304546 M τ 0 c₁ ^ 2 = 0 := by
    linear_combination w120671 -
      (w304546 M (w004090 γ τ) 0 c₁ + h 0 * w304546 M τ 0 c₁) * e1
  rcases mul_eq_zero.mp key with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') w431313

end w439130.w611278

