import P.M35447

noncomputable section

namespace w439130.w902588.w647378

namespace w862749

section Group

variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F] (K : Type) [Field K] [Algebra K Ω]

def w200833 : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {τ | v113175 F τ}
  one_mem' := ⟨RingEquiv.refl F, fun _ => rfl⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨j₁, h₁⟩ ⟨j₂, h₂⟩
    exact ⟨j₂.trans j₁, fun c => by simp [h₁, h₂]⟩
  inv_mem' := by
    rintro τ ⟨j, h⟩
    refine ⟨j.symm, fun c => j.injective ?_⟩
    rw [RingEquiv.apply_symm_apply, h]
    simp

end Group

theorem v688444 {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (M : IntermediateField ℂ Ω) [Algebra.IsAlgebraic M Ω] (i e : Ω →+* Ω')
    (w278394 : ∀ m ∈ M, i m = e m) (z : Ω) : ∃ r, e z = i r := by
  set P := (minpoly M z).map (algebraMap M Ω) with hP
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  have hcomp : i.comp (algebraMap M Ω) = e.comp (algebraMap M Ω) := by
    ext m
    exact w278394 m m.2
  have hz : (P.map i).eval (e z) = 0 := by
    rw [hP, Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))] at hz
  simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    hP0, sub_eq_zero] at hz
  obtain ⟨a, -, ha⟩ := hz
  exact ⟨a, ha⟩

theorem w741986 {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [w030724 Ω F]
    [Algebra.IsAlgebraic (w265185 Ω F) Ω] (hC : v745445) (hg : 2 ≤ w236986 Ω F) (x : Ω)
    (hx : ∀ τ ∈ w200833 F (w265185 Ω F), τ x = x) : x ∈ w265185 Ω F := by
  have : IsAlgClosed Ω := w030724.w026728 F
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have w763468 : ∀ m ∈ w265185 Ω F, i.toRingHom m = e.toRingHom m :=
    fun m hm => hm Ω' F' i e j j' hi he
  choose ρ hρ using v688444 (w265185 Ω F) i.toRingHom e.toRingHom w763468
  choose ρ' w694965 using v688444 (w265185 Ω F) e.toRingHom i.toRingHom fun m hm => (w763468 m hm).symm
  have w314531 : Function.Injective i := i.toRingHom.injective
  have w442668 : Function.Injective e := e.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hρ w694965
  let r : Ω ≃ₐ[w265185 Ω F] Ω :=
    { toFun := ρ
      invFun := ρ'
      left_inv := fun z => w442668 (by rw [← w694965, hρ])
      right_inv := fun z => w314531 (by rw [← hρ, w694965])
      map_mul' := fun a b => w314531 (by rw [← hρ, map_mul, map_mul, hρ, hρ])
      map_add' := fun a b => w314531 (by rw [← hρ, map_add, map_add, hρ, hρ])
      commutes' := fun m => w314531 (by rw [← hρ]; exact (w763468 m m.2).symm) }
  have w855606 : i.toRingHom.comp r.toRingEquiv.toRingHom = e.toRingHom := by
    ext z
    exact (hρ z).symm
  have hr : r ∈ w200833 F (w265185 Ω F) :=
    hC Ω F Ω' F' i.toRingHom j hi hg r.toRingEquiv j' (w855606 ▸ he)
  rw [hρ x]
  exact congrArg i (hx r hr).symm

end w862749

open w862749 in
theorem w713793 : w587655 := by
  intro hC hD g Ω F _ _ _ _ hG hg σ hσ
  have := hG.w482450
  have : IsAlgClosed Ω := hG.w482450.w026728
  have := hG.alg
  have : IsAlgClosure (w265185 Ω F) Ω := ⟨inferInstance, hG.alg⟩
  have : CharZero (w265185 Ω F) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : IsGalois (w265185 Ω F) Ω := {}
  have hg' : 2 ≤ w236986 Ω F := hG.w858492 ▸ hg
  obtain ⟨s, hs⟩ := hD Ω F 0
  let K : IntermediateField (w265185 Ω F) Ω := IntermediateField.adjoin (w265185 Ω F) (s : Set Ω)
  have : FiniteDimensional (w265185 Ω F) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have w562863 : K.fixingSubgroup ≤ w200833 F (w265185 Ω F) := by
    intro τ hτ
    obtain ⟨j, hj, -⟩ := hs τ.toRingEquiv fun c hc =>
      (mem_fixingSubgroup_iff _).1 hτ c (IntermediateField.subset_adjoin _ _ hc)
    exact ⟨j, hj⟩
  have hopen :=
    Subgroup.isOpen_mono w562863 K.fixingSubgroup_isOpen
  let H : ClosedSubgroup (Ω ≃ₐ[w265185 Ω F] Ω) :=
    ⟨w200833 F (w265185 Ω F), Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : IntermediateField.fixedField H.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_bot]
    exact ⟨⟨x, w741986 hC hg' x fun τ hτ => hx ⟨τ, hτ⟩⟩, rfl⟩
  have htop : w200833 (Ω := Ω) F (w265185 Ω F) = ⊤ := by
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hfix, IntermediateField.fixingSubgroup_bot] at this
    exact this.symm
  let σ' : Ω ≃ₐ[w265185 Ω F] Ω := AlgEquiv.ofRingEquiv (f := σ) fun m => hσ m m.2
  have hσ' : σ' ∈ w200833 (Ω := Ω) F (w265185 Ω F) := htop ▸ Subgroup.mem_top σ'
  exact hσ'

end w439130.w902588.w647378
