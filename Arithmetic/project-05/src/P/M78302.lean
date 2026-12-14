module
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w883088
open TensorProduct Module

private theorem w854602 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, w513829⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J w513829 => h J w513829)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

private theorem w789081 {E A B : Type} [Field E] [IsAlgClosed E] [CommRing A]
    [IsDomain A] [Algebra E A] [Algebra.FiniteType E A] [CommRing B] [IsDomain B] [Algebra E B]
    {x y : A ⊗[E] B} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  classical
  by_contra! hxy
  obtain ⟨hx, hy⟩ := hxy
  set b := Basis.ofVectorSpace E B
  set c := Algebra.TensorProduct.basis A b
  obtain ⟨i, hi⟩ : ∃ i, c.repr x i ≠ 0 := by
    by_contra! h0
    exact hx (c.repr.injective (by ext k; simp [h0]))
  obtain ⟨j, hj⟩ : ∃ j, c.repr y j ≠ 0 := by
    by_contra! h0
    exact hy (c.repr.injective (by ext k; simp [h0]))
  obtain ⟨φ, hφ⟩ := w854602 (E := E) (mul_ne_zero hi hj)
  let ev : A ⊗[E] B →ₐ[E] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId E B).comp φ) (AlgHom.id E B) fun _ _ => Commute.all _ _
  have w000881 : ∀ z k, b.repr (ev z) k = φ (c.repr z k) := by
    intro z k
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      simp [ev, c, Algebra.TensorProduct.basis_repr_tmul, Algebra.ofId_apply, ← Algebra.smul_def]
    | add p q hp hq => simp [hp, hq]
  rw [map_mul] at hφ
  have hx' : ev x ≠ 0 := fun h0 => left_ne_zero_of_mul hφ (by rw [← w000881, h0]; simp)
  have hy' : ev y ≠ 0 := fun h0 => right_ne_zero_of_mul hφ (by rw [← w000881, h0]; simp)
  exact mul_ne_zero hx' hy' (by rw [← map_mul, h, map_zero])

private theorem w824556 {E A B : Type} [Field E] [IsAlgClosed E] [CommRing A]
    [IsDomain A] [Algebra E A] [CommRing B] [IsDomain B] [Algebra E B] [Algebra.FiniteType E B]
    {x y : A ⊗[E] B} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  let e := Algebra.TensorProduct.comm E A B
  have h' : e x * e y = 0 := by rw [← map_mul, h, map_zero]
  rcases w789081 h' with h0 | h0
  · exact Or.inl (e.injective (h0.trans (map_zero e).symm))
  · exact Or.inr (e.injective (h0.trans (map_zero e).symm))

theorem w650454 {E A B : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A] [Algebra E A]
    [CommRing B] [IsDomain B] [Algebra E B] : IsDomain (A ⊗[E] B) := by
  have : Nontrivial (A ⊗[E] B) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain E A B
    (algebraMap E A).injective (algebraMap E B).injective
  have : NoZeroDivisors (A ⊗[E] B) := by
    refine ⟨fun {x y} h => ?_⟩
    obtain ⟨C₁, hC₁, hx⟩ := exists_fg_and_mem_baseChange (A := A) x
    obtain ⟨C₂, hC₂, hy⟩ := exists_fg_and_mem_baseChange (A := A) y
    have hmono : ∀ {D : Subalgebra E B}, D ≤ C₁ ⊔ C₂ → D.baseChange A ≤ (C₁ ⊔ C₂).baseChange A := by
      rintro D hD _ ⟨w, rfl⟩
      refine ⟨Algebra.TensorProduct.map (AlgHom.id A A) (Subalgebra.inclusion hD) w, ?_⟩
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a d => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
    obtain ⟨x', rfl⟩ := hmono le_sup_left hx
    obtain ⟨y', rfl⟩ := hmono le_sup_right hy
    have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id A A) (C₁ ⊔ C₂).val) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := A) (C₁ ⊔ C₂).val.toLinearMap Subtype.val_injective
    haveI : Algebra.FiniteType E (C₁ ⊔ C₂ : Subalgebra E B) :=
      (Subalgebra.fg_iff_finiteType _).1 (hC₁.sup hC₂)
    have h' : x' * y' = 0 := hinj (by rw [map_mul, map_zero]; exact h)
    rcases w824556 h' with h0 | h0
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr (by rw [h0, map_zero])
  exact NoZeroDivisors.to_isDomain _

end w387988.w430892.w883088
