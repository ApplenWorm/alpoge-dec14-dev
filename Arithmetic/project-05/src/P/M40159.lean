module
public import P.M79652
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

theorem w096859 (hR : w893318) (hD : w945519) (hE : w179014) {k : Type}
    [Field k] [NumberField k] {V : w667230 k} (K : V.v211053) (hK : K.w487496) (τ : Fin V.dim → V.K)
    (hτ : AlgebraicIndependent ℚ τ) : ∃ φ : V.K, K.w943873 (φ • v633096 τ) := by
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨-, w107538, w197245⟩ := hD k V τ hτ
  obtain ⟨E, w960514, w952469⟩ := hE k V.K V.dim (hR k V) w107538
  have h1 : E (v633096 τ) = 1 := by
    have hm : (Matrix.of fun i j => w107538 j (τ i)) = 1 := by
      ext i j
      simp [w197245, Matrix.one_apply]
    rw [v633096, w960514, hm, Matrix.det_one]
  refine ⟨E ω, ?_⟩
  have w399353 : ω = E ω • v633096 τ := by
    apply w952469
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rwa [← w399353]

end w439130.v875870.w066109
