import P.M49325
import P.M06372
import P.M65570
import P.M84517

noncomputable section

namespace w439130.w611278.w949397

open Complex Matrix w242173.K w595962

variable {g : ℕ} {ι : Type} [Fintype ι]

theorem w468055 {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    (h : w100347 f Λ) (w₀ : Fin g → ℂ) : w100347 (fun w => f (w + w₀)) Λ where
  differentiable := h.differentiable.comp (differentiable_id.add_const w₀)
  ne_zero z := h.ne_zero (z + w₀)
  w808836 z t c e := by
    rw [fderiv_comp_add_right] at e
    exact h.w808836 (z + w₀) t c e
  fibre z w := by
    rw [h.fibre (z + w₀) (w + w₀), add_sub_add_right_eq_sub]
  compact := by
    obtain ⟨K, hK, hc⟩ := h.compact
    refine ⟨(fun x => x - w₀) '' K, hK.image (continuous_id.sub continuous_const), fun z => ?_⟩
    obtain ⟨w, hw, hm⟩ := hc (z + w₀)
    refine ⟨w - w₀, ⟨w, hw, rfl⟩, ?_⟩
    rwa [show z - (w - w₀) = z + w₀ - w by abel]

private def w521261 (c : w935068 g 2) : ℂ :=
  ex (-(w991742 2 c ⬝ᵥ w042242 2 c))

private theorem w254412 (c : w935068 g 2) : w521261 c ≠ 0 :=
  w384488 _

private theorem w727312 {Ω : Matrix (Fin g) (Fin g) ℂ} (w976298 : Ω.IsSymm) (w : Fin g → ℂ)
    (c : w935068 g 2) :
    w619250 2 Ω w c = w521261 c * w352600 2 Ω ((2 : ℂ) • w) c := by
  rw [w963072 w976298 w c]
  simp [w521261, w352600]

private theorem w450143 {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (w976298 : Ω.IsSymm)
    (w492681 : Ω'.IsSymm) (w w' : Fin g → ℂ) (a : ℂ) :
    w619250 2 Ω w = a • w619250 2 Ω' w' ↔
      w352600 2 Ω ((2 : ℂ) • w) = a • w352600 2 Ω' ((2 : ℂ) • w') := by
  constructor <;> intro e <;> funext c <;> have e' := congrFun e c <;>
    simp only [Pi.smul_apply, smul_eq_mul, w727312 w976298, w727312 w492681] at e' ⊢
  · exact mul_left_cancel₀ (w254412 c) (by rw [e']; ring)
  · rw [e']; ring

theorem w431049 : w009592 := by
  intro g τ τ' hτ hτ' w059894
  have h : w421579 τ := hτ
  have h' : w421579 τ' := hτ'
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have k : ∀ w, ∃ w', ∃ a : ℂ, w619250 2 τ w = a • w619250 2 τ' w' := by
    intro w
    obtain ⟨z', κ, hκ, e⟩ := w059894 ((2 : ℂ) • w)
    refine ⟨(2 : ℂ)⁻¹ • z', κ⁻¹, (w450143 h.1 h'.1 _ _ _).2 ?_⟩
    rw [smul_inv_smul₀ two, e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  obtain ⟨w₀, a₀, e₀⟩ := k 0
  have emb' := w468055 (w177399 h') w₀
  have k' : ∀ w, ∃ w', ∃ a : ℂ, w619250 2 τ w = a • (fun v => w619250 2 τ' (v + w₀)) w' := by
    intro w
    obtain ⟨w', a, e⟩ := k w
    exact ⟨w' - w₀, a, by simpa using e⟩
  obtain ⟨T, -, hT⟩ := (w177399 h).w226178 emb' k' ⟨a₀, by simpa using e₀⟩
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • w₀, fun z => ?_⟩
  obtain ⟨a, e⟩ := hT ((2 : ℂ)⁻¹ • z)
  have e2 := (w450143 h.1 h'.1 _ _ a).1 e
  rw [smul_inv_smul₀ two, smul_add, ← map_smul, smul_inv_smul₀ two] at e2
  have ha : a ≠ 0 := by
    rintro rfl
    exact (w177399 h).ne_zero _ (by rw [e, zero_smul])
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [LinearMap.toMatrix'_mulVec, e2, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rfl

end w439130.w611278.w949397
