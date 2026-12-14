import P.M35447

noncomputable section

namespace w439130.w902588.w647378.w048852

open scoped TensorProduct

variable {k F k' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Algebra k k']

theorem w514405 {S : Type} [CommRing S] (g₁ : k' →+* S) (g₂ : F →+* S)
    (h : ∀ c, g₁ (algebraMap k k' c) = g₂ (algebraMap k F c)) :
    ∃ ψ : k' ⊗[k] F →+* S, ∀ a f, ψ (a ⊗ₜ f) = g₁ a * g₂ f := by
  let _ : Algebra k S := (g₁.comp (algebraMap k k')).toAlgebra
  let f₁ : k' →ₐ[k] S := { g₁ with commutes' := fun _ => rfl }
  let f₂ : F →ₐ[k] S := { g₂ with commutes' := fun c => (h c).symm }
  exact ⟨(Algebra.TensorProduct.productMap f₁ f₂).toRingHom, fun a f => rfl⟩

theorem w429599 {σ : k ≃+* k} {φ : F ≃+* F}
    (hφ : ∀ c, φ (algebraMap k F c) = algebraMap k F (σ c)) {ι : Type} {v : ι → F}
    (w573381 : LinearIndependent k v) : LinearIndependent k (φ ∘ v) := by
  rw [linearIndependent_iff] at w573381 ⊢
  intro l hl
  have hsum : φ (Finsupp.linearCombination k v (l.mapRange σ.symm (map_zero _))) =
      Finsupp.linearCombination k (φ ∘ v) l := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h := fun x (a : k) => a • v x) (fun _ => zero_smul _ _),
      map_finsuppSum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hφ, RingEquiv.apply_symm_apply]
    rfl
  rw [← hsum, map_eq_zero_iff φ φ.injective] at hl
  ext x
  simpa using congrArg (· x) (w573381 _ hl)

theorem w024054 {S : Type} [Field S] [Algebra k' S] (e : k' ≃+* k') (g₂ : F →+* S)
    (ψ : k' ⊗[k] F →+* S) (hψ : ∀ a f, ψ (a ⊗ₜ f) = algebraMap k' S (e a) * g₂ f)
    (hli : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (g₂ ∘ v)) :
    Function.Injective ψ := by
  let b := Module.Basis.ofVectorSpace k F
  let B := Algebra.TensorProduct.basis k' b
  rw [injective_iff_map_eq_zero]
  intro t ht
  have key : ψ t = Finsupp.linearCombination k' (g₂ ∘ b) ((B.repr t).mapRange e (map_zero e)) := by
    conv_lhs => rw [← B.linearCombination_repr t]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h := fun x (a : k') => a • (g₂ ∘ b) x) (fun _ => zero_smul _ _),
      map_finsuppSum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Algebra.TensorProduct.basis_repr_symm_apply', hψ, Algebra.smul_def]
    rfl
  have hl := (linearIndependent_iff.mp (hli _ b b.linearIndependent)) _ (key ▸ ht)
  have hr : B.repr t = 0 := by
    ext x
    simpa using congrArg (· x) hl
  simpa using hr

theorem w350652 {L : Type} [Field L] [Algebra k' L] [IsDomain (k' ⊗[k] F)] (j : F →+* L)
    (hgen : IntermediateField.adjoin k' (Set.range j) = ⊤) (g : k' ⊗[k] F →+* L)
    (hg : Function.Injective g) (hc : ∀ c, algebraMap k' L c ∈ g.range) (hj : ∀ f, j f ∈ g.range) :
    Function.Surjective (IsFractionRing.lift (K := FractionRing (k' ⊗[k] F)) hg) := by
  intro z
  have hz : z ∈ (IsFractionRing.lift (K := FractionRing (k' ⊗[k] F)) hg).fieldRange := by
    rw [IsFractionRing.lift_fieldRange]
    let C' : IntermediateField k' L :=
      (Subfield.closure (g.range : Set L)).toIntermediateField fun c => Subfield.subset_closure (hc c)
    have hle : IntermediateField.adjoin k' (Set.range j) ≤ C' :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨f, rfl⟩
        exact Subfield.subset_closure (hj f))
    rw [hgen] at hle
    exact hle IntermediateField.mem_top
  obtain ⟨w, hw⟩ := hz
  exact ⟨w, hw⟩

end w439130.w902588.w647378.w048852

namespace w439130.w902588.w647378

open w048852
open scoped TensorProduct

theorem w964340 : w177464 := by
  intro _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj σ τ hτ hσ
  obtain ⟨φ, hφ⟩ := hσ
  let _ : Algebra k k' := i.toAlgebra
  have hli := (hE.1 k F k' F' i j hj).2.2.2.1
  obtain ⟨m, hm⟩ := w514405 (k := k) (algebraMap k' F') j fun c => (hj.comm c).symm
  obtain ⟨w652736, w807459⟩ := w514405 (k := k) ((algebraMap k' F').comp τ.toRingHom)
    (j.comp φ.toRingHom) fun c => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingHom.algebraMap_toAlgebra, hτ, hφ, hj.comm]
  have hmi : Function.Injective m :=
    w024054 (RingEquiv.refl k') j m (fun a f => by simp [hm]) hli
  have w366857 : Function.Injective w652736 :=
    w024054 τ (j.comp φ.toRingHom) w652736 (fun a f => by simpa using w807459 a f)
      fun ι v w573381 => hli ι (φ ∘ v) (w429599 hφ w573381)
  have : IsDomain (k' ⊗[k] F) := hmi.isDomain m
  let K := FractionRing (k' ⊗[k] F)
  have hms := w350652 j hj.gen m hmi (fun c => ⟨c ⊗ₜ 1, by simp [hm]⟩)
    fun f => ⟨1 ⊗ₜ f, by simp [hm]⟩
  have hψs := w350652 j hj.gen w652736 w366857
    (fun c => ⟨τ.symm c ⊗ₜ 1, by simp [w807459]⟩) fun f => ⟨1 ⊗ₜ φ.symm f, by simp [w807459]⟩
  let e₁ : K ≃+* F' := RingEquiv.ofBijective _ ⟨(IsFractionRing.lift (K := K) hmi).injective, hms⟩
  let e₂ : K ≃+* F' := RingEquiv.ofBijective _ ⟨(IsFractionRing.lift (K := K) w366857).injective, hψs⟩
  refine ⟨e₁.symm.trans e₂, fun c => ?_⟩
  have h₁ : e₁.symm (algebraMap k' F' c) = algebraMap (k' ⊗[k] F) K (c ⊗ₜ 1) := by
    rw [RingEquiv.symm_apply_eq]
    change _ = IsFractionRing.lift hmi _
    rw [IsFractionRing.lift_algebraMap, hm, map_one, mul_one]
  rw [RingEquiv.trans_apply, h₁]
  change IsFractionRing.lift w366857 _ = _
  rw [IsFractionRing.lift_algebraMap, w807459]
  simp

end w439130.w902588.w647378
