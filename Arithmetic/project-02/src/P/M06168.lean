import P.M31453

namespace w439130.v240138.w357451
open TensorProduct
variable {k Ω P : Type} [Field k] [Field Ω] [Algebra k Ω] [AddCommGroup P] [Module k P]

theorem w742584 {A T : Type} [AddCommGroup A] [AddCommGroup T] [Module Ω T] (ρ : A →+ P) (τ : A →+ T)
    (hs : ∀ (c : k) a, ∃ a', ρ a' = c • ρ a ∧ τ a' = algebraMap k Ω c • τ a) (h0 : ∀ a, ρ a = 0 → τ a = 0) :
    ∃ S : Ω ⊗[k] P →+ T, ∀ ω a, S (ω ⊗ₜ ρ a) = ω • τ a := by
  let _ : Module k T := Module.compHom T (algebraMap k Ω)
  have : IsScalarTower k Ω T := ⟨fun c ω t => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let Γ : Submodule k (P × T) :=
    { (ρ.prod τ).range with
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        obtain ⟨a', h, h'⟩ := hs c a
        exact ⟨a', Prod.ext h h'⟩ }
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.fst k P T ∘ₗ Γ.subtype) (by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨_, a, rfl⟩ h
    exact Subtype.ext (Prod.ext h (h0 a h)))
  refine ⟨((LinearMap.snd k P T ∘ₗ Γ.subtype ∘ₗ g).liftBaseChange Ω).toAddMonoidHom, fun ω a => ?_⟩
  have := LinearMap.congr_fun hg ⟨_, a, rfl⟩
  change g (ρ a) = _ at this
  simp [this]

theorem w493493 {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] (f : P →ₗ[k] X)
    (g : P →ₗ[k] Y) (h : LinearMap.ker f ≤ LinearMap.ker g) : ∃ r : X →ₗ[k] Y, r ∘ₗ f = g := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective ((LinearMap.ker f).liftQ f le_rfl)
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨(LinearMap.ker f).liftQ g h ∘ₗ r, LinearMap.ext fun x => ?_⟩
  have := LinearMap.congr_fun hr (Submodule.Quotient.mk x)
  change r (f x) = _ at this
  simp [this]

theorem w945366 {o : P} (ho : o ≠ 0) : ((1 : Ω) ⊗ₜ[k] o) ≠ 0 := fun e => by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k ho
  have := congrArg (fun x => TensorProduct.rid k Ω (l.lTensor Ω x)) e
  simp [hl] at this

theorem w114200 {o : P} (ho : o ≠ 0) (A B : Submodule k P) (h : ∀ x ∈ A, x ∈ B → ∃ c : k, x = c • o)
    (ε : Ω ⊗[k] P) (hA : A.mkQ.lTensor Ω ε = 0) (hB : B.mkQ.lTensor Ω ε = 0) : ∃ ω : Ω, ε = ω ⊗ₜ o := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k ho
  obtain ⟨r, hr⟩ := w493493 (A.mkQ.prod B.mkQ) (LinearMap.id - l.smulRight o) (by
    intro x hx
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ] at hx
    obtain ⟨c, rfl⟩ := h x hx.1 hx.2
    simp [hl])
  have e : LinearMap.id - l.smulRight o =
      (r ∘ₗ LinearMap.inl k _ _) ∘ₗ A.mkQ + (r ∘ₗ LinearMap.inr k _ _) ∘ₗ B.mkQ := by
    rw [← hr]; ext x; simp [← map_add]
  have := congrArg (fun g => LinearMap.lTensor Ω g ε) e
  simp only [LinearMap.lTensor_sub, LinearMap.lTensor_add, LinearMap.lTensor_comp, LinearMap.lTensor_id,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, hA, hB, map_zero, add_zero, LinearMap.id_apply,
    sub_eq_zero] at this
  refine ⟨TensorProduct.rid k Ω (l.lTensor Ω ε), this.trans ?_⟩
  clear this hA hB
  induction ε with
  | tmul ω x => simp [smul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]

theorem v748150 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra R k] [Algebra R Ω]
    [IsScalarTower R k Ω] :
    Function.Injective (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R k Ω) (AlgHom.id R A)) := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := Ω))
  refine Function.LeftInverse.injective (g := (l.restrictScalars R).rTensor A) fun x => ?_
  induction x with
  | tmul c x => simp [Algebra.algebraMap_eq_smul_one c, hl]
  | add x y hx hy => simp only [map_add, hx, hy]

end w439130.v240138.w357451
