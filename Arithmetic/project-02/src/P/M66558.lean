import P.M81413
import P.M70609

noncomputable section

open scoped LaurentSeries TensorProduct

namespace w439130.w705092.w541206.v476208.w438592.v911848.w029185

open w439130.w705092.w541206

variable {R : Type} [CommRing R] {g : ℕ}

def v920160 (C : w569116 R g) (l : {l : ℕ // l ∉ C.w658876}) : C.ring :=
  ⟨C.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩

private theorem w592176 {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : (c • y).1 = c • y.1 := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, w752861, HahnSeries.single_zero_mul_eq_smul]

theorem w426232 {C : w569116 R g} (hC : C.v225906) : LinearIndependent R (v920160 C) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) hs
  simp only [AddSubmonoidClass.coe_finsetSum, w592176, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, v920160] at h
  rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), hC.w730648 i.1 i.2 i.1 i.2] at h
  · simpa using h
  · intro j _ hji
    have w713276 : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hC.w730648 j.1 j.2 i.1 i.2]
    simp [w713276]

theorem w567789 {C : w569116 R g} (hC : C.v225906) :
    (⊤ : Submodule R C.ring) ≤ Submodule.span R (Set.range (v920160 C)) := by
  classical
  intro y _
  let S := (v476208.w438592.w589792.v413340.w473326 y.1).toFinset
  let w : ℕ → C.ring := fun l => if h : l ∈ C.w658876 then 0 else y.1.coeff (-(l : ℤ)) • v920160 C ⟨l, h⟩
  have hw : ∀ l, w l ∈ Submodule.span R (Set.range (v920160 C)) := fun l => by
    by_cases h : l ∈ C.w658876
    · simp only [w, h, ↓reduceDIte]; exact zero_mem _
    · simp only [w, h, ↓reduceDIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hw' : ∀ l, (w l).1 = y.1.coeff (-(l : ℤ)) • C.f l := fun l => by
    by_cases h : l ∈ C.w658876
    · simp only [w, h, ↓reduceDIte, ZeroMemClass.coe_zero, hC.zero l h, smul_zero]
    · simp only [w, h, ↓reduceDIte, w592176, v920160]
  have hy : y.1 = ∑ l ∈ S, y.1.coeff (-(l : ℤ)) • C.f l := by
    conv_lhs => rw [(v476208.w438592.w589792.v413340.w761177 C hC y.1).1 y.2]
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, S]
    intro h0
    exact hl (by simp [h0])
  have hz : (∑ l ∈ S, w l) = y := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hy]
    exact Finset.sum_congr rfl fun l _ => hw' l)
  rw [← hz]
  exact Submodule.sum_mem _ fun l _ => hw l

def v469795 {C : w569116 R g} (hC : C.v225906) : Module.Basis {l : ℕ // l ∉ C.w658876} R C.ring :=
  Module.Basis.mk (w426232 hC) (w567789 hC)

theorem v834984 {C : w569116 R g} (hC : C.v225906) (l : {l : ℕ // l ∉ C.w658876}) :
    v469795 hC l = v920160 C l := by
  simp [v469795]

def w560990 (C : w569116 R g) {L : Type} [CommRing L] (ρ : R →+* L) : C.ring →+* (C.map ρ).ring :=
  ((w439130.w705092.w541206.BaseChange.v938832 ρ).comp (C.ring.val : C.ring →+* R⸨X⸩)).codRestrict
    (C.map ρ).ring fun y => w439130.w705092.w541206.BaseChange.w843667 ρ y.2

theorem w372200 {R : Type} [CommRing R] {g : ℕ} (C : w569116 R g)
    (hC : C.v225906) [Algebra.FormallySmooth R C.ring] {L : Type} [Field L] (ρ : R →+* L) :
    Algebra.FormallySmooth L (C.map ρ).ring := by
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (C.map ρ).ring := ((algebraMap L (C.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (C.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : C.ring →ₐ[R] (C.map ρ).ring :=
    { w560990 C ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [w752861, w439130.w705092.w541206.BaseChange.w611220, w752861] }
  let e₀ : L ⊗[R] C.ring →ₐ[L] (C.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let w067630 := Algebra.TensorProduct.basis L (v469795 hC)
  have w573381 : ∀ i, e₀ (w067630 i) = ⟨(C.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, v834984]
    rfl
  have hli : LinearIndependent L fun i => e₀ (w067630 i) := by
    have h := w426232 (w439130.w705092.w541206.BaseChange.w121456 ρ hC)
    have heq : (fun i : {l : ℕ // l ∉ C.w658876} => e₀ (w067630 i)) = v920160 (C.map ρ) :=
      funext fun i => by rw [w573381]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (w067630 i)) ∘ₗ w067630.repr.toLinearMap :=
      w067630.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (w067630 i)) ∘ₗ w067630.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (w067630 i)) from hli).comp
        w067630.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (C.map ρ).ring ≤ e₀.range.map (C.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩)

end w439130.w705092.w541206.v476208.w438592.v911848.w029185
