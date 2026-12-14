module
public import P.M39924

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
  {e : (Fin 2 → ZMod p) →+ w316265 W}

lemma w016111 (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

lemma w177401 (P : w316265 W) : w465311 W 1 P = P := by
  cases P <;> rfl

lemma w345412 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    w465311 W (σ * τ) P = w465311 W σ (w465311 W τ P) := by
  cases P <;> rfl

lemma w518739 (he : w900482 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    w465311 W σ (e v) ∈ e.range :=
  he.2 _ (by rw [← map_nsmul, ← map_nsmul, w016111, map_zero, map_zero])

noncomputable def w112543 (he : w900482 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  (AddMonoidHom.mem_range.mp (w518739 he σ v)).choose

lemma w770720 (he : w900482 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    e (w112543 he σ v) = w465311 W σ (e v) :=
  (AddMonoidHom.mem_range.mp (w518739 he σ v)).choose_spec

noncomputable def w717318 (he : w900482 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := w112543 he σ
  map_zero' := he.1 (by simp [w770720])
  map_add' v w := he.1 (by simp [w770720])

noncomputable def w829820 (he : w900482 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((w717318 he σ).toZModLinearMap p)

lemma w748932 (he : w900482 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    w465311 W σ (e v) = e (w829820 he σ *ᵥ v) := by
  rw [w829820, LinearMap.toMatrix'_mulVec]
  exact (w770720 he σ v).symm

lemma w028444 (he : w900482 W p e)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, w465311 W σ (e v) = e (A *ᵥ v)) : w829820 he σ = A :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact he.1 (by rw [← w748932, h])

noncomputable def w617005 (he : w900482 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := w829820 he
  map_one' := w028444 he fun v => by rw [w177401, Matrix.one_mulVec]
  map_mul' σ τ := w028444 he fun v => by
    rw [w345412, w748932 he τ, w748932 he σ, Matrix.mulVec_mulVec]

noncomputable def w951080 (he : w900482 W p e) : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (w617005 he).toHomUnits

theorem w342285 (he : w900482 W p e) (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (v : Fin 2 → ZMod p) :
    w465311 W σ (e v) = e ((w951080 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  w748932 he σ v

theorem w885260 (he : w900482 W p e) {σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    {g : GL (Fin 2) (ZMod p)} (h : ∀ v, w465311 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v)) :
    w951080 he σ = g :=
  Units.ext (w028444 he h)

theorem w576990 (he : w900482 W p e)
    (h : ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ (w951080 he).range) : w763110 W p := by
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (h g)
  exact ⟨σ, fun v => by rw [w342285 he, hσ]; rfl⟩

end w387988.v622112
