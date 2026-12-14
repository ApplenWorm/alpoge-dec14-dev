module
public import P.M82107
public import P.M91246
public import P.M98598
public import P.M55368

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

private theorem w090636 {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (ι : K →+* ℂ) {W₀ : WeierstrassCurve K} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, w565881 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := w019208 ι hx
  obtain ⟨y', rfl⟩ := w019208 ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

open scoped Classical in
private theorem w889758 {F : Type} [Field F] (W : WeierstrassCurve F)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure F →+* ℂ)
    (hι : (W.baseChange (AlgebraicClosure F)).map ι = W')
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (w443867 : ∀ x, τ (ι x) = ι (g x)) (P : w316265 W) :
    w565881 τ hτ (w565881 ι hι P) = w565881 ι hι (w465311 W g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (w465311 W g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := w038762 ι hι hxy
    obtain ⟨h₂, e₂⟩ := w038762 τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, w465311 W g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := w038762 ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [Point.some.injEq]
    exact ⟨w443867 x, w443867 y⟩

theorem w008438 (hU : w778656) (hF : w513139) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {p : ℕ}
    (hp : p.Prime) (h : w763110 W p) :
    ∃ e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point, w831277 (W.map σ) p e ∧
      ∀ g : SL(2, ZMod p), ∃ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
        (τ : ℂ →+* ℂ).comp σ = σ ∧ ∀ v,
          w565881 (τ : ℂ →+* ℂ) h (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  classical
  let K := AlgebraicClosure F
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : K →+* ℂ := (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).toRingHom
  have w054579 : ι.comp (algebraMap F K) = σ := by
    ext a
    exact (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).commutes a
  have hρ : (W.baseChange K).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, w054579]
  have : CharZero K := ι.charZero
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨e₀, ⟨he₀, hr₀⟩, hg₀⟩ := h
  refine ⟨(w565881 ι hρ).comp e₀, ⟨(w616696 ι hρ).comp he₀, ?_⟩, ?_⟩
  · rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := w216671 hU hF W σ hΔ hp.pos hxy hT
      obtain ⟨P, hP⟩ := w090636 ι hρ hxy hx hy
      have hpP : p • P = 0 :=
        w616696 ι hρ (by rw [map_nsmul, hP, map_zero]; exact hT)
      obtain ⟨v, w573381⟩ := hr₀ P hpP
      exact ⟨v, by simp [w573381, hP]⟩
  · intro g
    obtain ⟨g', hg'⟩ := hg₀ g
    obtain ⟨τ, hτ⟩ := w081133 ι (ι.comp (g' : K →+* K))
    have w850144 : (τ : ℂ →+* ℂ).comp σ = σ := by
      ext a
      rw [← w054579]
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hτ]
      exact congrArg ι (g'.commutes a)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, w850144]
    refine ⟨τ, hW, w850144, fun v => ?_⟩
    simp only [AddMonoidHom.comp_apply]
    rw [w889758 W ι hρ g' (τ : ℂ →+* ℂ) hW (fun x => hτ x), hg' v]

end w387988
