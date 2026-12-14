module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870.w753611
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230

variable {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}

theorem w863058 (hFE : w179014) (w205450 : w893318) (hCF : w127531)
    (𝒜 : V.v420879 q s) (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (w197245 : ∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.v211053} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.w943873 (φ • v633096 𝒜.τ)) (hκ : K.w660656 (𝒜.U i) κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (O : ValuationSubring V.K) (hO : w032380 O (𝒜.t i)) :
    ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * v511422 (⇑w107538) (𝒜.t i ∘ I)) := by
  obtain ⟨x, hx⟩ := hU
  have w336326 : κ ≠ 0 := by
    intro h0
    exact (hκ x hx).1 (by simp [h0])
  have w018247 : φ ≠ 0 := by
    intro h0
    exact hK.1 (by simp [h0])
  obtain ⟨I, c, w515693, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • v633096 𝒜.τ) κ O ⟨x, hx⟩
    (𝒜.w817967 i) hK hκ hO
  obtain ⟨E, hE, -⟩ := hFE k V.K V.dim (w205450 k V) w107538
  have w950536 : ∀ z : Fin V.dim → V.K, E (v633096 z) = v511422 (⇑w107538) z := fun z => hE z
  have hτ : E (v633096 𝒜.τ) = 1 := by
    rw [w950536]
    unfold v511422
    have : (Matrix.of fun a b => w107538 b (𝒜.τ a)) = (1 : Matrix (Fin V.dim) (Fin V.dim) V.K) := by
      ext a b
      simp [w197245, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have key : κ⁻¹ * φ = c * v511422 (⇑w107538) (𝒜.t i ∘ I) := by
    have := congrArg E hc
    rw [map_smul, map_smul, map_smul, hτ, w950536] at this
    simpa [smul_eq_mul, mul_assoc] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [w336326, w018247] at key
  refine ⟨I, ?_⟩
  have w107972 : κ / φ * v511422 (⇑w107538) (𝒜.t i ∘ I) = c⁻¹ := by
    have hj : v511422 (⇑w107538) (𝒜.t i ∘ I) = κ⁻¹ * φ / c := by
      rw [key]; field_simp
    rw [hj]; field_simp
  rw [w107972]
  have hle : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 w515693
  calc (1 : _) = O.valuation (c * c⁻¹) := by rw [mul_inv_cancel₀ hc0, map_one]
    _ = O.valuation c * O.valuation c⁻¹ := map_mul _ _ _
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_left' hle

end w439130.v875870.w753611
