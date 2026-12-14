import P.M43977
import P.M62919

set_option autoImplicit false
noncomputable section
namespace w803620.w475470
open Set
theorem w363700 (w786356 : w803620.w785269) : w803620.w148903 := by
  intro k F K _ _ _ _ _ _ _ _ _ _ _ w331580 w413455 _ U N ⟨σ, w674330, w399631, z, D, τ, ω, γ₀, ty, hω, f, hf, a0, w544947⟩ β κ _ _ _ _ s y w684822 tb
  obtain ⟨Ω, L, S, w616722, iL, w609057, w119408, w594692, w298439, w535439, w026482, w247127, w187560, w181762, w552612, w742451, w850106, w392929, O, φ, t, ξ, w005195, j, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179, w206190, h12, h13, w428469, w147580, w306891, w299581⟩ :=
    w165965 (w844369 w331580 ty.fg) w413455 ty.tb w684822 tb τ ty.const ((w786356.1 k F ty.fg σ z D ty.tow387038).2 τ ty) ω fun i => (hω i).1
  refine ⟨Ω, L, S, σ, w616722, iL, w609057, w674330, w399631, w119408, w594692, w298439, w535439, w026482, w247127, w187560, w181762, w552612, w742451, w850106, w392929, O, φ, t, z, ξ, w005195, j, MvPowerSeries.coeff γ₀ f,
    h1, ty.tb, h2, h3, h4, ⟨h5, h7.2.1, w911673⟩, h7, w376869, w004267, w754179, w206190, h12, h13, w428469, w147580, w306891, a0, fun γ l => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, γ₀ = Finsupp.equivFunOnFinite.symm γ + δ := exists_add_of_le fun i => (l i).trans_eq (hω i).2.symm
  obtain ⟨_, ⟨n, u, c, hU, rfl⟩, m⟩ := v105279 ω (MvPowerSeries.coeff γ₀ f) (w380327 τ U) (by
    rintro _ ⟨n, u, c, hU, rfl⟩ i
    refine ⟨_, ⟨n, u, fun l => D i (c l), hU, rfl⟩, fun α => ?_⟩
    simp only [v762676, map_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ty.w107538, map_mul, map_add, map_natCast, map_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) δ (Finsupp.equivFunOnFinite.symm γ) ⟨f, hf, by
      rw [← hδ]
      exact ⟨⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]⟩, w544947⟩⟩
  exact w299581 U _ _ n u c hU m
end w803620.w475470
