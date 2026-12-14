import P.M32806
import P.M84045
import P.M11196

set_option autoImplicit false
noncomputable section
namespace w803620.w826208
open IntermediateField Set Cardinal
variable {k K A F L Ω₀ Ω σ ι : Type} [Field k] [Field K] [Field A] [Field F] [Field L] [Field Ω₀] [Field Ω]

theorem v341924 [IsAlgClosed A] [CharZero A] [Algebra A Ω₀] [Algebra Ω₀ Ω] [Algebra A Ω] [IsScalarTower A Ω₀ Ω] {u : σ → Ω} (w465623 : AlgebraicIndependent Ω₀ u) (v : ι → Ω)
    (w573381 : ∀ i, ¬ AlgebraicIndependent A fun o : Option σ => o.elim (v i) u) (h : LinearIndependent A v) : LinearIndependent Ω₀ v := by
  obtain ⟨M, w, hw, b, m⟩ := v072991 (w465623.restrictScalars (algebraMap A Ω₀).injective)
  rw [← hw] at w465623
  exact w897264.v341924 (fun a ha => mem_bot.2 (minpoly.mem_range_of_degree_eq_one A a (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible ha.isIntegral))))
    M.val b w465623 (ψ := fun i => ⟨v i, m _ (w573381 i)⟩) (LinearIndependent.of_comp M.val.toLinearMap h)

variable [Algebra k K] [Algebra k Ω₀] [IsAlgClosed Ω₀]
theorem v537254 [CharZero k] [Algebra Ω₀ Ω] [Algebra k Ω] [IsScalarTower k Ω₀ Ω] [Algebra k F] [Algebra F Ω₀] [IsScalarTower k F Ω₀] (x : K →ₐ[k] Ω) (z : σ → K)
    (w465623 : AlgebraicIndependent Ω₀ (x ∘ z)) (Y : Set (K →ₐ[k] Ω₀)) {y₀ : K →ₐ[k] Ω₀} (m₀ : y₀ ∈ Y)
    (good : ∀ y ∈ Y, ∀ a, ¬ AlgebraicIndependent (ac y) (x ∘ fun o : Option σ => o.elim a z)) (hF : ∀ c : Ω₀, (∀ y ∈ Y, c ∈ ac y) → IsAlgebraic F c) :
    Algebra.trdeg k K ≤ Algebra.trdeg k F + #σ := by
  let _ : Algebra F Ω := ((algebraMap Ω₀ Ω).comp (algebraMap F Ω₀)).toAlgebra
  have : IsScalarTower F Ω₀ Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower k F Ω := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k Ω₀ Ω, IsScalarTower.algebraMap_apply k F Ω₀]
    rfl
  have e : ∀ a, (x ∘ fun o : Option σ => o.elim a z) = fun o => o.elim (x a) (x ∘ z) := fun a => funext fun o => by cases o <;> rfl
  obtain ⟨N, w, -, b, m⟩ := v072991 (w465623.restrictScalars (algebraMap F Ω₀).injective)
  obtain ⟨y, -⟩ := v934469 x (N.val.restrictScalars k) fun a => ⟨⟨x a, m _ fun h => good y₀ m₀ a (by
    rw [← e] at h
    have h1 := (mono _).1 (h.extendScalars (algebraicClosure F Ω₀))
    refine ((mono _).2 (w730013 ac Y _ (fun c hc => mem_algebraicClosure_iff.2 (hF c hc)) _ (fun y hy s => ?_) h1)).restrictScalars (algebraMap (ac y₀) Ω₀).injective
    have := w015082 y
    have : CharZero (ac y) := charZero_of_injective_algebraMap (algebraMap k _).injective
    refine v341924 w465623 _ fun i => ?_
    have := good y hy (i.1.prod fun o n => o.elim a z ^ n)
    rw [e, map_finsuppProd] at this
    simp only [map_pow] at this
    exact this)⟩, rfl⟩
  rw [b.cardinalMk_eq_trdeg, trdeg_add_eq k F]
  exact trdeg_le_of_injective y y.injective

theorem w708684 [Algebra K Ω₀] [IsScalarTower k K Ω₀] (x : K →ₐ[k] Ω₀) (F : IntermediateField k K) (hF : ∀ a, algebraMap K Ω₀ a ∈ ac x → a ∈ F) (Y : Set (K →ₐ[k] Ω₀))
    (m : IsScalarTower.toAlgHom k K Ω₀ ∈ Y) (m' : ∀ s : Ω₀ →ₐ[K] Ω₀, (s.restrictScalars k).comp x ∈ Y) (c : Ω₀) (hc : ∀ y ∈ Y, c ∈ ac y) : IsAlgebraic F c :=
  w670872 (ac x) F hF (w069943 (hc _ m)) fun s c' e => w252582 x (s.restrictScalars k) (by
    rw [show s.restrictScalars k c' = c from e]
    exact hc _ (m' s))

set_option maxHeartbeats 800000 in
theorem v892529 : w803620.w811979 := by
  intro k K _ _ _ _ fg ρ ρ' d inv h L _ _ x x' r hd
  obtain ⟨Ω₀, _, _, _, ⟨ι⟩⟩ : ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : IsAlgClosed Ω₀) (_ : Algebra k Ω₀), Nonempty (L →ₐ[k] Ω₀) :=
    ⟨AlgebraicClosure L, _, inferInstance, _, ⟨IsScalarTower.toAlgHom k L _⟩⟩
  obtain ⟨x₁', e₁⟩ := v934469 x' ((adjoin x.fieldRange (range x')).val.restrictScalars k) fun a => ⟨⟨x' a, subset_adjoin _ _ ⟨a, rfl⟩⟩, rfl⟩
  have e₂ : Subtype.val ∘ x₁' = x' := funext (AlgHom.congr_fun e₁)
  have top : adjoin x.fieldRange (range x₁') = ⊤ := lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp, e₂])
  generalize adjoin x.fieldRange (range x') = L₁ at hd x₁' e₁ e₂ top
  have := w897264.w084031 (Algebra.adjoin x.fieldRange (range x₁')) top fun a ha => isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin ha⟩ : Algebra.adjoin x.fieldRange (range x₁'))
  have : FaithfulSMul x.fieldRange L₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨t, ht, b⟩ := exists_isTranscendenceBasis_subset (R := x.fieldRange) (range x₁')
  have hσ : #t = d := b.cardinalMk_eq_trdeg.trans hd
  have : Finite t := Cardinal.lt_aleph0_iff_finite.1 (hσ ▸ Cardinal.natCast_lt_aleph0)
  choose z hz using fun i : t => ht i.2
  rw [← show x₁' ∘ z = Subtype.val from funext hz] at b
  obtain ⟨Ω, _, _, _, _, j, hj, w465623⟩ := mk b ((ι.comp x').comp x.equivFieldRange.symm.toAlgHom)
  have hj' : ∀ a, algebraMap Ω₀ Ω (ι.comp x' a) = j (algebraMap x.fieldRange L₁ (x.equivFieldRange a)) := fun a =>
    ((hj _).trans (congrArg (fun c => algebraMap Ω₀ Ω (ι (x' c))) (x.equivFieldRange.symm_apply_apply a))).symm
  have r₁ : ρ Ω ((IsScalarTower.toAlgHom k Ω₀ Ω).comp (ι.comp x')) (j.comp x₁') := by
    rw [show (IsScalarTower.toAlgHom k Ω₀ Ω).comp (ι.comp x') = j.comp ((IsScalarTower.toAlgHom k x.fieldRange L₁).comp x.equivFieldRange.toAlgHom) from
      AlgHom.ext hj', inv, ← inv _ _ (L₁.val.restrictScalars k), e₁]
    exact r
  let f : (ac x).comap x' →+* algebraicClosure x.fieldRange L := (x'.toRingHom.comp (algebraMap ((ac x).comap x') K)).codRestrict _ fun a => a.2
  refine ⟨(ac x).comap x', fun a ha => mem_bot.2 ⟨⟨a, w451896.2 (by_contra fun n => Transcendental.algebraicClosure n
    (ha.ringHom_of_comp_eq f x'.toRingHom f.injective rfl))⟩, rfl⟩, le_antisymm ?_ ?_, fun a ha => w451896.1 ha⟩
  · let _ := (ι.comp x').toRingHom.toAlgebra
    have : IsScalarTower k K Ω₀ := .of_algebraMap_eq fun c => ((ι.comp x').commutes c).symm
    have c := v537254 (F := (ac x).comap x') (j.comp x₁') z w465623 {y | y = ι.comp x' ∨ ρ Ω₀ y (ι.comp x')} (Or.inl rfl) (by
      rintro y (rfl | hy) a H
      · exact w973213 hσ hd.le _ (v159054 x.equivFieldRange _ j.toRingHom hj' (w := x₁' ∘ fun o : Option t => o.elim a z) H)
      · exact w312980 hσ ((h Ω _ _).2 ((h Ω _ _).1 _ ((inv _ _ (IsScalarTower.toAlgHom k Ω₀ Ω) _ _).2 hy) r₁)) _ (fun o => ⟨_, rfl⟩)
          (v159054 (AlgHom.equivFieldRange _) y (RingHom.id Ω) (fun _ => rfl) (w := j.comp x₁' ∘ fun o : Option t => o.elim a z) H))
      (w708684 (ι.comp x) ((ac x).comap x') (fun a ha => w252582 x ι (c := x' a) ha) _ (Or.inl (AlgHom.ext fun _ => rfl)) fun s => Or.inr (by
        have := (inv _ _ (s.restrictScalars k) _ _).2 ((inv _ _ ι _ _).2 r)
        rwa [show (s.restrictScalars k).comp (ι.comp x') = ι.comp x' from AlgHom.ext s.commutes] at this))
    obtain ⟨τ, _, u, hu⟩ := w897264.w163539 fg
    have : FaithfulSMul k ((ac x).comap x') := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    have : FaithfulSMul ((ac x).comap x') K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    have e := trdeg_add_eq k ((ac x).comap x') (A := K)
    have fin : Algebra.trdeg k ((ac x).comap x') < ℵ₀ := (self_le_add_right _ _).trans_lt (by
      rw [e, ← hu.cardinalMk_eq_trdeg]
      exact Cardinal.lt_aleph0_of_finite τ)
    rw [← e, hσ, add_comm, add_comm _ (d : Cardinal)] at c
    exact (Cardinal.add_le_add_iff_of_lt_aleph0 fin).1 c
  · have i : AlgebraicIndependent x.fieldRange (x' ∘ z) := by
      rw [← e₂]
      exact b.1.map' (f := L₁.val) Subtype.val_injective
    have i' : AlgebraicIndependent (algebraicClosure x.fieldRange L) (x'.toRingHom ∘ z) := i.algebraicClosure
    exact hσ.ge.trans (AlgebraicIndependent.of_ringHom_of_comp_eq f x'.toRingHom i' f.injective rfl).cardinalMk_le_trdeg

end w803620.w826208
