import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

section w235492

variable {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
  [Algebra F w687479] [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F w687479 K]

lemma w897226 [NumberField F] : IsGalois F w687479 := by
  have : Algebra.IsAlgebraic F w687479 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F w687479 := ⟨inferInstance, this⟩
  exact {}

def w070127 [Algebra.IsPushout F K₀ w687479 K] (γ : w687479 ≃ₐ[F] w687479) : K ≃ₐ[F] K :=
  ((Algebra.IsPushout.equiv F K₀ w687479 K).symm.restrictScalars F).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ).trans
      ((Algebra.IsPushout.equiv F K₀ w687479 K).restrictScalars F))

lemma w288487 [Algebra.IsPushout F K₀ w687479 K] (γ : w687479 ≃ₐ[F] w687479)
    (t : K₀ ⊗[F] w687479) :
    w070127 (K₀ := K₀) γ (Algebra.IsPushout.equiv F K₀ w687479 K t) =
      Algebra.IsPushout.equiv F K₀ w687479 K
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ t) := by
  simp [w070127]

lemma w447503 [Algebra.IsPushout F K₀ w687479 K] (γ : w687479 ≃ₐ[F] w687479) (a : K₀)
    (c : w687479) :
    w070127 (K₀ := K₀) γ (algebraMap K₀ K a * algebraMap w687479 K c) =
      algebraMap K₀ K a * algebraMap w687479 K (γ c) := by
  rw [← Algebra.IsPushout.equiv_tmul F K₀ w687479 K a c, w288487,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.IsPushout.equiv_tmul]
  rfl

lemma w122403 [Algebra.IsPushout F K₀ w687479 K] (γ : w687479 ≃ₐ[F] w687479) (c : w687479) :
    w070127 (K₀ := K₀) γ (algebraMap w687479 K c) = algebraMap w687479 K (γ c) := by
  have h := w447503 (K₀ := K₀) (K := K) γ 1 c
  simpa only [map_one, one_mul] using h

lemma w151021 [Algebra.IsPushout F K₀ w687479 K] (γ : w687479 ≃ₐ[F] w687479) (a : K₀) :
    w070127 (K₀ := K₀) γ (algebraMap K₀ K a) = algebraMap K₀ K a := by
  have h := w447503 (K₀ := K₀) (K := K) γ a 1
  simpa only [map_one, mul_one] using h

lemma w460543 [Algebra.IsPushout F K₀ w687479 K] (f g : K →ₐ[F] K)
    (h₁ : ∀ c, f (algebraMap w687479 K c) = g (algebraMap w687479 K c))
    (h₂ : ∀ a, f (algebraMap K₀ K a) = g (algebraMap K₀ K a)) (x : K) : f x = g x := by
  have : f = g := Algebra.IsPushout.algHom_ext (R := F) (S := K₀) (R' := w687479)
    (S' := K) (h₁ := AlgHom.ext h₁) (h₂ := AlgHom.ext h₂)
  rw [this]

def w118228 [Algebra.IsPushout F K₀ w687479 K] : (w687479 ≃ₐ[F] w687479) →* (K ≃+* K) where
  toFun γ := (w070127 (K₀ := K₀) γ).toRingEquiv
  map_one' := by
    ext x
    change w070127 (K₀ := K₀) 1 x = x
    exact w460543 (K₀ := K₀) (w070127 (K₀ := K₀) 1).toAlgHom (AlgHom.id F K)
      (fun c => by rw [AlgEquiv.toAlgHom_apply, w122403]; rfl)
      (fun a => by rw [AlgEquiv.toAlgHom_apply, w151021]; rfl) x
  map_mul' γ δ := by
    ext x
    change w070127 (K₀ := K₀) (γ * δ) x =
      w070127 (K₀ := K₀) γ (w070127 (K₀ := K₀) δ x)
    exact w460543 (K₀ := K₀) (w070127 (K₀ := K₀) (γ * δ)).toAlgHom
      ((w070127 (K₀ := K₀) γ).toAlgHom.comp (w070127 (K₀ := K₀) δ).toAlgHom)
      (fun c => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, w122403, w122403, w122403]
        rfl)
      (fun a => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, w151021, w151021, w151021]) x

end w235492

theorem w711236 : w882050 := by
  intro w593544 F K₀ _ _ _ _ w653367 K _ _ _ _ _ _ _ _ X d hadj hx hD
  have w900837 : IsGalois F w687479 := w897226
  have halg : Algebra.IsAlgebraic F w687479 := inferInstance
  have hpo : Algebra.IsPushout F K₀ w687479 K := (w593544.w012388 F K₀ w687479 K w653367 halg hadj).1
  have hbc : IsBaseChange w687479 (IsScalarTower.toAlgHom F K₀ K).toLinearMap := hpo.symm.out
  refine ⟨⟨w118228 (K₀ := K₀), fun γ c => w122403 γ c,
    fun γ a => w151021 γ a⟩, ?_, ?_⟩
  · intro φ hφ
    let b := Module.Basis.ofVectorSpace F K₀
    let B := hbc.basis b
    have hB : ∀ i, B i = algebraMap K₀ K (b i) := fun i => by
      simp [B, IsBaseChange.basis_apply]
    have hfix : ∀ (γ : w687479 ≃ₐ[F] w687479) i, γ (B.repr φ i) = B.repr φ i := by
      intro γ i
      have h1 : w070127 (K₀ := K₀) γ φ = φ :=
        hφ (w118228 (K₀ := K₀) γ) (fun a => w151021 γ a)
      set c := B.repr φ with hc
      have hsum : φ = Finsupp.linearCombination w687479 B c := (B.linearCombination_repr φ).symm
      have h2 : w070127 (K₀ := K₀) γ φ =
          Finsupp.linearCombination w687479 B (c.mapRange γ (map_zero γ)) := by
        conv_lhs => rw [hsum]
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB, Algebra.smul_def, Algebra.smul_def, mul_comm, mul_comm (algebraMap w687479 K _)]
        exact w447503 γ (b j) (c j)
      have h3 := congrArg (fun y => B.repr y i) (h2.symm.trans h1)
      simpa [Module.Basis.repr_linearCombination] using h3
    have hmem : φ ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
      rw [← B.linearCombination_repr φ, Finsupp.linearCombination_apply]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨f, hf⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr φ i)).2 (fun γ => hfix γ i)
      have w521748 : B i ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
        rw [hB]; exact AlgHom.mem_range_self (IsScalarTower.toAlgHom F K₀ K) (b i)
      beta_reduce
      rw [← hf, algebraMap_smul]
      exact Subalgebra.smul_mem _ w521748 f
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, by simpa using hy⟩
  · intro N e he
    have hs : LinearIndepOn F id (Set.range e) := he.linearIndepOn_id
    let b := Module.Basis.extend hs
    let B := hbc.basis b
    let g : Fin N → hs.extend (Set.subset_univ _) :=
      fun i => ⟨e i, hs.subset_extend _ ⟨i, rfl⟩⟩
    have hg : Function.Injective g := fun i j h => he.injective (congrArg Subtype.val h)
    have := B.linearIndependent.comp g hg
    convert this using 1
    funext i
    simp [B, g, IsBaseChange.basis_apply, b, Module.Basis.coe_extend]

end w439130.w893729.Scheme
