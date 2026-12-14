import Mathlib
import P.M21610
import P.M63649
import P.M57080
import P.M96409

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex

variable {g : ℕ}

private theorem w963817 (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  have hmul : v886128 (γ * δ).1 = v886128 γ.1 * v886128 δ.1 := by
    exact Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, hmul, ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1]

private theorem v834731 (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := w465531 g
  have w313712 : v886128 (1 : w467740 g).1 = 1 := by simp [v886128]
  rw [h1, w313712, (h3 τ).1]

private theorem w893910 (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem w078427 (γ : w467740 g) : ContinuousOn (v089970 γ.1) (w499241 g) := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  have : v089970 γ.1 = w913766 (v886128 γ.1) := funext fun τ => h1 γ.1 τ
  rw [this]
  exact (h4 _ (h2 γ).1).1

private theorem w497016 {M : ℕ} {σ τ : w300491 g} (π : w529675 g M ≃ w529675 g M) (ζ : w529675 g M → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (s : ℂ) (h : ∀ i, w814753 M σ (π i) = s * ζ i * w814753 M τ i)
    (T : Finset (w529675 g M)) :
    ‖w814753 M σ‖ ≤ ‖s‖ * ‖w814753 M τ‖ ∧
      ‖w344779 M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ T.card * ‖w344779 M T τ‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [← π.apply_symm_apply j, h, norm_mul, norm_mul, hζ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  · simp only [w344779, Finset.prod_map, Equiv.coe_toEmbedding, h, norm_prod, norm_mul, hζ,
      Finset.prod_mul_distrib, Finset.prod_const, norm_pow, one_pow, mul_one]

theorem w070886 : w025473 := by
  intro g M 𝒯 hL ε hε
  obtain ⟨-, hnormal, hfin, -⟩ := w146316 g M 𝒯 hL
  obtain ⟨hM, -, c, c', -, hc', hcc, -, w418967, -, hB⟩ := hL
  obtain ⟨-, w127870, w359596, -, -⟩ := w542662 g
  obtain ⟨C, δ, hδ, w554030⟩ := hB.decay
  set R : ℝ := -Real.log (ε * δ ^ 4 ^ g / C) / δ with hR
  set K₀ : Set (w300491 g) := {σ | v354052 c' σ ∧ w893002 σ ≤ R}
  have w170940 : K₀ ⊆ w499241 g := fun σ hσ => hσ.1.1
  set reps : Set (w467740 g) := Set.range fun q : w467740 g ⧸ w006465 g M => q.out
  have w684135 : reps.Finite := Set.finite_range _
  refine ⟨⋃ r ∈ reps, v089970 r.1 '' K₀, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun r _ => Set.image_subset_iff.2 fun σ hσ => w893910 r (w170940 hσ)
  · exact w684135.isCompact_biUnion fun r _ =>
      (w359596 c' R hc').image_of_continuousOn ((w078427 r).mono w170940)
  intro T hT τ hτ hineq
  obtain ⟨γ, hγ⟩ := w418967 τ hτ
  have hσ : v354052 c' (v089970 γ.1 τ) := w127870 c c' _ hc' hcc hγ
  obtain ⟨π, ζ, hζ, w651083, hs⟩ := hB.mono γ
  obtain ⟨s, -, hsi⟩ := hs τ hτ
  have w357060 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))
  obtain ⟨hnorm, w613870⟩ := w497016 π ζ w357060 s hsi T
  rw [hB.card T hT] at w613870
  have w502249 : ε * ‖w814753 M (v089970 γ.1 τ)‖ ^ 4 ^ g ≤ ‖w344779 M (T.map π.toEmbedding) (v089970 γ.1 τ)‖ := by
    rw [w613870]
    calc ε * ‖w814753 M (v089970 γ.1 τ)‖ ^ 4 ^ g ≤ ε * (‖s‖ * ‖w814753 M τ‖) ^ 4 ^ g := by gcongr
      _ = ‖s‖ ^ 4 ^ g * (ε * ‖w814753 M τ‖ ^ 4 ^ g) := by ring
      _ ≤ ‖s‖ ^ 4 ^ g * ‖w344779 M T τ‖ := by gcongr
  obtain ⟨⟨i, hi⟩, -, w111552⟩ := w554030 _ hσ
  have w800715 : ε * δ ^ 4 ^ g ≤ C * Real.exp (-(δ * w893002 (v089970 γ.1 τ))) := by
    calc ε * δ ^ 4 ^ g ≤ ε * ‖w814753 M (v089970 γ.1 τ)‖ ^ 4 ^ g := by
          gcongr
          exact hi.trans (norm_le_pi_norm _ i)
      _ ≤ _ := w502249
      _ ≤ _ := w111552 _ (w651083 T hT)
  have hpos : 0 < ε * δ ^ 4 ^ g := by positivity
  have hC : 0 < C := by
    by_contra hC
    have : C * Real.exp (-(δ * w893002 (v089970 γ.1 τ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos _).le
    linarith
  have w592256 : w893002 (v089970 γ.1 τ) ≤ R := by
    have h1 : ε * δ ^ 4 ^ g / C ≤ Real.exp (-(δ * w893002 (v089970 γ.1 τ))) := by
      rw [div_le_iff₀ hC]; linarith
    have h2 := Real.log_le_log (div_pos hpos hC) h1
    rw [Real.log_exp] at h2
    rw [hR, le_div_iff₀ hδ]
    linarith
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) γ⁻¹
  set r : w467740 g := (QuotientGroup.mk γ⁻¹ : w467740 g ⧸ w006465 g M).out
  refine ⟨r * h⁻¹ * r⁻¹, hnormal.conj_mem _ (inv_mem h.2) r, v089970 r.1 (v089970 γ.1 τ),
    Set.mem_biUnion ⟨_, rfl⟩ ⟨_, ⟨hσ, w592256⟩, rfl⟩, ?_⟩
  have w619246 : v089970 γ.1 τ ∈ w499241 g := hσ.1
  rw [← w963817 _ _ w619246, ← w963817 _ _ hτ]
  have : r * h⁻¹ * r⁻¹ * r * γ = 1 := by rw [hh, Subgroup.coe_inv]; group
  rw [this, v834731]

end w810138
