module
public import P.M98314
public import P.M91246
public import P.M98598
public import P.M55368
public import P.M47382
public import P.M47446

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {W : WeierstrassCurve F}

private theorem w248798 {L : Type} [Field L] [IsAlgClosed L] (ι : L →+* ℂ)
    {W₀ : WeierstrassCurve L} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, w565881 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := w019208 ι hx
  obtain ⟨y', rfl⟩ := w019208 ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

private theorem w380897 {E : Type} [Field E] (W₁ : WeierstrassCurve E)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure E →+* ℂ)
    (hι : (W₁.baseChange (AlgebraicClosure E)).map ι = W')
    (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (w443867 : ∀ x, τ (ι x) = ι (g x)) (P : w316265 W₁) :
    w565881 τ hτ (w565881 ι hι P) = w565881 ι hι (w465311 W₁ g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (w465311 W₁ g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := w038762 ι hι hxy
    obtain ⟨h₂, e₂⟩ := w038762 τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, w465311 W₁ g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := w038762 ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨w443867 x, w443867 y⟩

theorem w389055 (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ)
    (hf : κ.comp f = σ) (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      w565881 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    ∃ T : w316265 (W.map f), addOrderOf T = addOrderOf P ∧
      ∀ g, w465311 (W.map f) g T ∈ AddSubgroup.zmultiples T := by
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
  obtain ⟨T, hT⟩ : ∃ T, w565881 ι hρ T = P := by
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := w216671 w352910 w532041
        W σ hΔ hP hxy (addOrderOf_nsmul_eq_zero _)
      exact w248798 ι hρ hxy hx hy
  subst hT
  refine ⟨T, addOrderOf_injective _ (w616696 ι hρ) T |>.symm, fun g => ?_⟩
  obtain ⟨τ, hτ⟩ := w081133 ι (ι.comp (g : L →+* L))
  have w525561 : ∀ x, τ (κ x) = κ x := fun x => by
    rw [← w306972]
    simp only [RingHom.comp_apply, hτ]
    exact congrArg ι (g.commutes x)
  have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
    rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
    congr 1
    ext x
    exact w525561 (f x)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hstab τ hW w525561)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, w616696 ι hρ ?_⟩
  rw [map_zsmul, hk, w380897 (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW
    (fun x => hτ x)]

theorem w268682 {B : ℕ → ℕ} (hB : w873721 B) (hΔ : W.Δ ≠ 0) (w672386 : w182528 W)
    (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ) (hf : κ.comp f = σ) {m : ℕ} (hm : finrank ℚ K ≤ m)
    (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      w565881 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    addOrderOf P ≤ B m := by
  obtain ⟨T, hT, hTs⟩ := w389055 hΔ σ f κ hf P hP hstab
  have w843004 : (W.map f).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero f).2 hΔ
  have w031339 : w182528 (W.map f) := fun σ' L hL α hα =>
    w672386 (σ'.comp f) L (by rwa [WeierstrassCurve.map_map] at hL) α hα
  exact hT ▸ hB K (W.map f) T m w843004 w031339 hm hTs

end w387988.v622112
