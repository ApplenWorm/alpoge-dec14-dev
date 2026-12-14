module
public import P.M38405
public import P.M12422

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual.w202453

open scoped TensorProduct
open Algebra.TensorProduct MvPolynomial

section Model

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E']
  (R : Subalgebra K E) (φ : E →ₐ[K] E')

def w318188 : L ⊗[K] R →ₐ[L] E' :=
  lift (Algebra.ofId L E') (φ.comp R.val) fun _ _ => Commute.all _ _

theorem w753879 (l : L) (r : R) :
    w318188 R φ (l ⊗ₜ r) = algebraMap L E' l * φ r := by
  simp [w318188]

theorem w020686
    (w745081 : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) :
    Function.Injective (w318188 (L := L) R φ) := by
  let b := Module.Free.chooseBasis K R
  let b' := Algebra.TensorProduct.basis L b
  have hK : LinearIndependent K (fun i => (b i : E)) :=
    b.linearIndependent.map' R.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hL : LinearIndependent L (w318188 R φ ∘ b') := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := w745081 _ _ (hK.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    have h2 := h.comp _ s.equivFin.injective
    convert h2 using 1
    funext i
    simp [b', w753879]
  have key : ∀ t, w318188 R φ t =
      Finsupp.linearCombination L (w318188 R φ ∘ b') (b'.repr t) := fun t => by
    conv_lhs => rw [← b'.linearCombination_repr t]
    exact Finsupp.apply_linearCombination L (w318188 R φ).toLinearMap _ _
  intro t₁ t₂ h
  exact b'.repr.injective ((show Function.Injective _ from hL) (by rw [← key, ← key, h]))

def w443406 : R →+* (w318188 (L := L) R φ).range :=
  (w318188 R φ).rangeRestrict.toRingHom.comp (includeRight : R →ₐ[K] L ⊗[K] R).toRingHom

theorem w895320 (r : R) : (w443406 (L := L) R φ r : E') = φ r := by
  simp [w443406, w753879]

theorem w115864 (k : K) :
    w443406 (L := L) R φ (algebraMap K R k) =
      algebraMap L (w318188 (L := L) R φ).range (algebraMap K L k) := by
  apply Subtype.ext
  rw [w895320]
  change φ (algebraMap K E k) = algebraMap L E' (algebraMap K L k)
  rw [φ.commutes, IsScalarTower.algebraMap_apply K L E']

theorem w615618 (l : L) (r : R) :
    (w318188 R φ).rangeRestrict (l ⊗ₜ r) =
      algebraMap L (w318188 (L := L) R φ).range l * w443406 R φ r := by
  apply Subtype.ext
  simp [w895320, w753879]

theorem w083325 (hinj : Function.Injective (w318188 (L := L) R φ))
    (r : R) : (AlgEquiv.ofInjective _ hinj).symm (w443406 R φ r) = (1 : L) ⊗ₜ r := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [w895320, AlgEquiv.ofInjective_apply, w753879, map_one, one_mul]

theorem w621426 (hR : R.FG) : (w318188 (L := L) R φ).range.FG := by
  have : Algebra.FiniteType K R := ⟨(Subalgebra.fg_top R).2 hR⟩
  rw [← Algebra.map_top]
  exact (Algebra.FiniteType.out : (⊤ : Subalgebra L (L ⊗[K] R)).FG).map _

theorem w428562 (hR : IsFractionRing R E)
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsFractionRing (w318188 (L := L) R φ).range E' := by
  set A := (w318188 (L := L) R φ).range
  have hφ : ∀ r : R, φ r ∈ A := fun r =>
    w895320 (L := L) R φ r ▸ (w443406 (L := L) R φ r).2
  have w005232 : Subfield.closure (A : Set E') = ⊤ := by
    rw [_root_.eq_top_iff, ← hgen, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
    · exact Subfield.subset_closure (A.algebraMap_mem l)
    · obtain ⟨r, t, -, rfl⟩ := IsFractionRing.div_surjective (A := R) a
      rw [map_div₀]
      exact div_mem (Subfield.subset_closure (hφ r)) (Subfield.subset_closure (hφ t))
  refine IsFractionRing.of_field A E' fun z => ?_
  have hz : z ∈ Subfield.closure (A : Set E') := w005232 ▸ Subfield.mem_top z
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hA : Subring.closure (A : Set E') = A.toSubring := Subring.closure_eq A.toSubring
  rw [hA] at hy hw
  exact ⟨⟨y, hy⟩, ⟨w, hw⟩, rfl⟩

theorem w291368 {ι : Type} (x : ι → R)
    (hx : AlgebraicIndependent K fun i => (x i : E))
    (hinj : Function.Injective (w318188 (L := L) R φ)) :
    AlgebraicIndependent L fun i => φ (x i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let w752815 : MvPolynomial ι K →ₐ[K] R := aeval x
  have haK : Function.Injective w752815 := by
    intro p q h
    apply hx
    have h2 := congrArg R.val h
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval] at h2
  have w428092 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L) w752815) :=
    Module.Flat.lTensor_preserves_injective_linearMap w752815.toLinearMap haK
  have heq : (aeval fun i => φ (x i) : MvPolynomial ι L →ₐ[L] E') =
      ((w318188 R φ).comp (Algebra.TensorProduct.map (AlgHom.id L L) w752815)).comp
        (algebraTensorAlgEquiv (σ := ι) K L).symm.toAlgHom := by
    ext i
    simp [algebraTensorAlgEquiv_symm_X, w753879, w752815]
  rw [heq]
  exact (hinj.comp w428092).comp (algebraTensorAlgEquiv (σ := ι) K L).symm.injective

theorem w836496 {ι : Type} (x : ι → R)
    (hx : IsTranscendenceBasis K fun i => (x i : E))
    (hinj : Function.Injective (w318188 (L := L) R φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsTranscendenceBasis L fun i => φ (x i) := by
  have hind := w291368 R φ x hx.1 hinj
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, ← algebraicClosure.eq_top_iff,
    _root_.eq_top_iff]
  intro y _
  have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) := hgen ▸ trivial
  refine (Subfield.closure_le (t := (algebraicClosure
    (IntermediateField.adjoin L (Set.range fun i => φ (x i))) E').toSubfield)).2 ?_ hy
  rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
  · refine mem_algebraicClosure_iff.2 ?_
    rw [IsScalarTower.algebraMap_apply L (IntermediateField.adjoin L (Set.range fun i => φ (x i)))
      E']
    exact isAlgebraic_algebraMap _
  · refine mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 ?_)
    have ha := (hx.isAlgebraic).isAlgebraic a
    set S := Algebra.adjoin K (Set.range fun i => (x i : E))
    set A := Algebra.adjoin L (Set.range fun i => φ (x i))
    have hle : S ≤ (A.restrictScalars K).comap φ := Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨i, rfl⟩)
    let ρ : S →+* A := (φ.toRingHom.comp S.val.toRingHom).codRestrict A fun y => hle y.2
    have hρ : Function.Injective ρ := fun y z h =>
      Subtype.val_injective (φ.toRingHom.injective (congrArg Subtype.val h))
    exact ha.ringHom_of_comp_eq ρ φ hρ (RingHom.ext fun _ => rfl)

end Model

section Norm

variable {g : ℕ} {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E'] (φ : E →ₐ[K] E')

abbrev v288993 (m : w219925 K E g)
    (hinj : Function.Injective (w318188 (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    w219925 L E' g where
  ring := (w318188 m.ring φ).range
  w045900 := w621426 m.ring φ m.w045900
  isFractionRing := w428562 m.ring φ m.isFractionRing hgen
  coord j := w443406 m.ring φ (m.coord j)
  isTranscendenceBasis := by
    convert w836496 m.ring φ m.coord m.isTranscendenceBasis hinj hgen using 1
    funext j
    exact w895320 m.ring φ (m.coord j)
  coeff := w443406 m.ring φ m.coeff
  coeff_ne_zero := by
    intro h
    have h2 : φ (m.coeff : E) = 0 := by rw [← w895320 (L := L) m.ring φ, h]; rfl
    exact m.coeff_ne_zero (by simpa using h2)

theorem w731822 (m : w219925 K E g)
    (hinj : Function.Injective (w318188 (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) (s : L →+* ℂ) :
    (v288993 φ m hinj hgen).w484065 s = m.w484065 (s.comp (algebraMap K L)) := by
  unfold w219925.w484065
  congr 1
  funext z
  let F : {ψ : (v288993 φ m hinj hgen).ring →+* ℂ //
      ψ.comp (algebraMap L (v288993 φ m hinj hgen).ring) = s ∧
        ∀ j, ψ ((v288993 φ m hinj hgen).coord j) = z j} →
      {χ : m.ring →+* ℂ // χ.comp (algebraMap K m.ring) = s.comp (algebraMap K L) ∧
        ∀ j, χ (m.coord j) = z j} := fun ψ =>
    ⟨ψ.1.comp (w443406 m.ring φ), RingHom.ext fun k => by
      simp only [RingHom.comp_apply]
      rw [w115864]
      exact RingHom.congr_fun ψ.2.1 _, fun j => ψ.2.2 j⟩
  have hF : Function.Bijective F := by
    constructor
    · intro ψ₁ ψ₂ h
      have h' : ∀ r, ψ₁.1 (w443406 m.ring φ r) = ψ₂.1 (w443406 m.ring φ r) := fun r =>
        RingHom.congr_fun (congrArg Subtype.val h) r
      apply Subtype.ext
      apply RingHom.ext
      intro y
      obtain ⟨t, rfl⟩ := (w318188 m.ring φ).rangeRestrict_surjective y
      induction t using TensorProduct.inductionOn with
      | tmul l r =>
        rw [w615618, map_mul, map_mul, h' r]
        congr 1
        exact (RingHom.congr_fun ψ₁.2.1 l).trans (RingHom.congr_fun ψ₂.2.1 l).symm
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    · intro χ
      let _ : Algebra L ℂ := s.toAlgebra
      let _ : Algebra K ℂ := (s.comp (algebraMap K L)).toAlgebra
      have _ : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let w570649 : m.ring →ₐ[K] ℂ := { χ.1 with commutes' := fun k => RingHom.congr_fun χ.2.1 k }
      let Λ : L ⊗[K] m.ring →ₐ[L] ℂ := lift (Algebra.ofId L ℂ) w570649 fun _ _ => Commute.all _ _
      let ψ : (v288993 φ m hinj hgen).ring →+* ℂ :=
        Λ.toRingHom.comp (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.toRingHom
      have hψ : ∀ r, ψ (w443406 m.ring φ r) = χ.1 r := fun r => by
        simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgEquiv.coe_toAlgHom]
        rw [w083325]
        simp [Λ, w570649]
      refine ⟨⟨ψ, RingHom.ext fun l => ?_, fun j => (hψ _).trans (χ.2.2 j)⟩,
        Subtype.ext (RingHom.ext hψ)⟩
      simp [ψ, Λ, RingHom.algebraMap_toAlgebra]
  exact Equiv.tsum_eq (Equiv.ofBijective F hF) (fun χ => (‖χ.1 m.coeff‖₊ : ENNReal) ^ 2)

end Norm

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']

theorem w940833 {φ : E →+* E'}
    (hc : w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) :
    letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
    ∃ φK : E →ₐ[K] E', (φK : E →+* E') = φ ∧
      (∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φK ∘ x)) ∧
      Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φK) = ⊤ := by
  obtain ⟨hsq, w745081, hgen⟩ := hc
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  refine ⟨{ φ with commutes' := fun k => RingHom.congr_fun hsq k }, rfl, ?_, hgen⟩
  have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have h₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [h₁, h₂] at w745081
  exact w745081

theorem w671730 {g : ℕ} {φ : E →+* E'}
    (hc : w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) (m : w219925 K E g) :
    ∃ m' : w219925 L E' g, (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.w484065 s = m.w484065 (s.comp (algebraMap K L)) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, w008876, w728969⟩ := w940833 hc
  have hinj := w020686 m.ring φK w008876
  exact ⟨v288993 φK m hinj w728969, fun j => w895320 m.ring φK (m.coord j),
    w895320 m.ring φK m.coeff, fun s => w731822 φK m hinj w728969 s⟩

theorem w714308 {ι : Type} {φ : E →+* E'}
    (hc : w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) {x : ι → E}
    (hx : AlgebraicIndependent K x) : AlgebraicIndependent L (φ ∘ x) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, w008876, -⟩ := w940833 hc
  have hinj := w020686 (⊤ : Subalgebra K E) φK w008876
  exact w291368 (⊤ : Subalgebra K E) φK (fun i => ⟨x i, trivial⟩) hx hinj

end w439130.w611278.Dual.w202453
