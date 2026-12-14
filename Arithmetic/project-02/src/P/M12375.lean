import P.M83255

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959

theorem w293678 : w139076 := by
  intro w188411 w489504 w027095 w993545 w482502 F _ _ r hr X w966046 hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, w910061, w925231, w128421, hnc, hgcd⟩ := w188411 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero w966046 hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have w217141 : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have w062432 := w489504 F a c ha hc hb
  rw [w217141] at w062432
  obtain ⟨w026888, w173738, a₂, hna, w094169, w986238, w620404, w186557⟩ := w027095 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, w668707, w779527, w414222, w776493⟩ := w027095 F r hr (c - a) hb
  obtain ⟨w916319, w761111, c₂, w235821, w396678, w382967, w892879, w378126⟩ := w027095 F r hr c hc
  obtain ⟨ζ, α, w537118, hsa, eα, na1, na2, w301742⟩ := w993545 F r (by omega) a ha
  obtain ⟨ξ, β, w582664, w718680, eβ, w612963, w361049, w169450⟩ := w993545 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, w717726, w859674, w163472⟩ := w482502 F a c hc
  refine ⟨⟨a, c, w026888, ub, w916319, w173738, nb, w761111, a₂, b₂, c₂, ζ, α, ξ, β, w537118, w582664, s₀, t₀, M₀,
    w986238, w779527, w382967, eα, eβ, w717726, hc, ⟨hna, hnb, w235821, hsa, w718680, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      w910061 := w910061
      w925231 := w925231
      w128421 := w128421
      w597550 := hnc
      gcd := hgcd
      w570589 := by linarith
      w537118 := ⟨w094169, w620404, w186557⟩
      w582664 := ⟨w668707, w414222, w776493⟩
      sc := ⟨w396678, w892879, w378126⟩
      w507729 := ⟨na1, na2, w301742⟩
      w527512 := ⟨w612963, w361049, w169450⟩
      w859674 := w859674
      w163472 := w163472 }

end w439130.F
