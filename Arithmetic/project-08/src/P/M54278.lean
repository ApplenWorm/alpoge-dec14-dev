module
public import P.M46286
public import P.M02309
public import P.M24084
public import P.M07475
public import P.M59147
public import P.M45873

namespace w387988

open PowerSeries Complex Filter Topology

public theorem w259513 : w616529 := by
  intro p j₀ u φ A hp h5 hu hφ hA w795580 w579418
  have w095346 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨_, _, _, h | h⟩ := hu
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := hu
    · have h4 : ((a : ℂ) + b * θ) ^ 4 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b * θ) * h1 + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
    · have w911673 : ((a : ℂ) + b * θ) ^ 6 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp w911673
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ)      = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b - ↑b * θ) * h1    + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
  obtain ⟨g, R, τ₀, ζ, e, a, b, c, d, he, hζ, w242663, w557112, hg, hg0, hg1, hR, w221876, w646646, w344452, w939040,
    w253493, w940972⟩ := w754720 hp hu
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have : w295793 a b c d τ₀ = 0 := by simp [w295793, h]
    rw [w646646] at this
    simp [this] at w242663
  have w979861 : AnalyticAt ℂ (w295793 a b c d) τ₀ := by
    unfold w295793
    fun_prop (disch := exact hcd)
  obtain ⟨ψ, hψ, w774950, w368949, w329750⟩ :=
    w590662 he hζ hg hg0 hg1 hR w221876 w979861 w646646 w939040 w253493
  rw [w344452] at w368949
  have w966584 : Tendsto (w295793 a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    simpa [w646646] using w979861.continuousAt.tendsto
  have hrel : ∀ᶠ τ in 𝓝 τ₀,
      w645424 (w295793 a b c d τ) = j₀ + ψ (w645424 τ - j₀) := by
    filter_upwards [w940972, w966584.eventually w940972, w329750] with τ h1 h2 h3
    rw [h2, h1, add_sub_cancel_left, ← h3]
  have w875038 : w645424 τ₀ = j₀ := by
    rw [w940972.self_of_nhds, hg0, zero_pow he.ne', add_zero]
  have hnc : ∀ᶠ τ in 𝓝[≠] τ₀, w645424 τ ≠ j₀ := by
    filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne hg1,
      nhdsWithin_le_nhds w940972] with τ h1 h2
    rw [h2, hg0] at *
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by simpa using h))
  have hpos : 0 < a * d - b * c := by rw [w557112]; exact_mod_cast hp.pos
  have w908484 := w800782 w242663 hpos w875038 hψ hrel hnc
  have w691869 := w184584 hψ w774950 w368949 w908484
  obtain rfl := w669369 w095346 hu0 hφ w691869
  have w000881 := w354403 hψ w579418
  have w587395 : ContinuousAt w645424 τ₀ := by
    have : ContinuousAt (fun τ ↦ (j₀ : ℂ) + g τ ^ e) τ₀ :=
      continuousAt_const.add (hg.continuousAt.pow e)
    exact this.congr (w940972.mono fun τ h ↦ h.symm)
  have w117856 : Tendsto (fun τ ↦ w645424 τ - j₀) (𝓝 τ₀) (𝓝 0) := by
    have := w587395.tendsto.sub_const (j₀ : ℂ)
    rwa [w875038, sub_self] at this
  have w307406 : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![w645424 τ, w645424 (w295793 a b c d τ)] A = 0 := by
    filter_upwards [w117856.eventually w000881, hrel] with τ h1 h2
    rw [h2]
    simpa using h1
  exact hA (w230919 hp w557112 w795580 w242663 w307406)

end w387988
