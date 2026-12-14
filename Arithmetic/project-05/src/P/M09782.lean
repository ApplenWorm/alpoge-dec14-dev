module
public import P.M69096

@[expose] public section

noncomputable section
namespace w439130.v875870.w961165
open w439130.v875870 w439130.V.w052580

theorem w564123 (hFE : w179014) {k K : Type} [Field k]
    [NumberField k] [Field K] [Algebra k K] [CharZero K] {n : ℕ} (hrank : Module.rank K Ω[K⁄k] = n)
    (w107538 : Module.Basis (Fin n) K (Derivation ℚ K K)) {τ y : Fin n → K}
    (w197245 : ∀ a b, w107538 b (τ a) = if a = b then 1 else 0) {a φ c : K}
    (h : a • φ • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (τ i)) =
      c • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (y i))) :
    a * φ = c * v511422 (fun j => w107538 j) y := by
  obtain ⟨E, hE, -⟩ := hFE k K n hrank w107538
  have hτ : (Matrix.of fun i j => w107538 j (τ i)).det = 1 := by
    have w313712 : (Matrix.of fun i j => w107538 j (τ i)) = 1 := by
      ext i j
      simp [w197245, Matrix.one_apply]
    rw [w313712, Matrix.det_one]
  have w745764 := congrArg E h
  simp only [map_smul, smul_eq_mul] at w745764
  rw [hE τ, hE y, hτ, mul_one] at w745764
  simpa [v511422, mul_assoc] using w745764

end w439130.v875870.w961165
