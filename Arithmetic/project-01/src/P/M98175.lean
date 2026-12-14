module
public import P.M16539

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w901816

theorem w833278 : w862661 := by
  intro L K _ _ _ g O T w477261 w483853 c ω ⟨n, a, u, ha, hω⟩
  classical
  have w938553 : ∀ v : Kˣ, ∃ b : Fin g → K, (∀ i, b i ∈ O) ∧
      (v : K)⁻¹ • KaehlerDifferential.D L K (v : K) = ∑ i, b i • KaehlerDifferential.D L K (T i) := by
    intro v
    obtain ⟨c₀, hc₀, h1, h2⟩ := w483853 v v.ne_zero
    obtain ⟨b, hb, hD⟩ := w477261 _ h1
    refine ⟨fun i => algebraMap L K c₀ / v * b i, fun i => mul_mem h2 (hb i), ?_⟩
    have w573381 : (v : K) = algebraMap L K c₀ * ((v : K) / algebraMap L K c₀) := (mul_div_cancel₀ _ hc₀).symm
    have w675665 : KaehlerDifferential.D L K (v : K) =
        algebraMap L K c₀ • KaehlerDifferential.D L K ((v : K) / algebraMap L K c₀) := by
      conv_lhs => rw [w573381]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    rw [w675665, hD, smul_smul, Finset.smul_sum]
    simp only [smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm (algebraMap L K c₀)]
  choose B hB w969555 using fun j i => w938553 (u j i)
  have w557112 : ∀ j, (Matrix.of (B j)).det ∈ O := by
    intro j
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun i _ => hB j (σ i) i) _
  refine ⟨∑ j, a j * (Matrix.of (B j)).det, sum_mem fun j _ => mul_mem (ha j) (w557112 j), ?_⟩
  rw [hω]
  congr 1
  simp_rw [w969555, w890030, smul_smul, Finset.sum_smul]

end w439130.w611278.w681870.w901816
