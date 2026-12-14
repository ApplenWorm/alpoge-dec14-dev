module
public import P.M82107
public import P.M91246
public import P.M98598
public import P.M55368
public import P.M50243

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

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

theorem w100986 (hU : w778656) (hF : w513139) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {K : Type}
    [Field K] [NumberField K] (κ : K →+* ℂ) (f : F →+* K) (hf : κ.comp f = σ) {p : ℕ}
    (hp : p.Prime) {e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point}
    (he : w831277 (W.map σ) p e)
    (w903114 : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
      (∀ x, τ (κ x) = κ x) → ∃ c : ZMod p, ∀ v, w565881 (τ : ℂ →+* ℂ) h (e v) = e (c • v)) :
    w526576 (W.map f) p := by
  classical
  let L := AlgebraicClosure K
  let _ : Algebra K ℂ := κ.toAlgebra
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).toRingHom
  have w306972 : ι.comp (algebraMap K L) = κ := by
    ext a
    exact (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).commutes a
  have hρ : ((W.map f).baseChange L).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, w306972, WeierstrassCurve.map_map, hf]
  have : CharZero L := ι.charZero
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have hex : ∀ T : (W.map σ).toAffine.Point, p • T = 0 → ∃ P, w565881 ι hρ P = T := by
    rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := w216671 hU hF W σ hΔ hp.pos hxy hT
      exact w090636 ι hρ hxy hx hy
  have w710571 : ∀ v : Fin 2 → ZMod p, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  choose g₀ hg₀ using fun v => hex (e v) (w710571 v)
  let e₀ : (Fin 2 → ZMod p) →+ w316265 (W.map f) :=
    AddMonoidHom.mk' g₀ fun a b =>
      w616696 ι hρ (by rw [map_add, hg₀, hg₀, hg₀, map_add])
  have he₀ : ∀ v, w565881 ι hρ (e₀ v) = e v := hg₀
  refine ⟨e₀, ⟨fun a b hab => he.1 (by rw [← he₀, ← he₀, hab]), fun T hT => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, w573381⟩ := he.2 (w565881 ι hρ T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨v, w616696 ι hρ (by rw [he₀, w573381])⟩
  · obtain ⟨τ, hτ⟩ := w081133 ι (ι.comp (g : L →+* L))
    have w525561 : ∀ x, τ (κ x) = κ x := fun x => by
      rw [← w306972]
      simp only [RingHom.comp_apply, hτ]
      exact congrArg ι (g.commutes x)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
      congr 1
      ext x
      exact w525561 (f x)
    obtain ⟨c, hc⟩ := w903114 τ hW w525561
    refine ⟨c, fun v => w616696 ι hρ ?_⟩
    rw [← w889758 (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW (fun x => hτ x), he₀, he₀, hc]

end w387988
