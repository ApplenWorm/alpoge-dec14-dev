module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w996916

section Construction

local instance (priority := 10000) v306080 : Algebra ℚ E := OreLocalization.instAlgebra

theorem w991419 (g : w260135) (n : ℕ) : (v608009 g).coeff n = derivative (g.coeff n) := by
  rw [v608009, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem w569272 : v608009 (C X) = 1 := by
  ext n : 1
  rw [w991419, coeff_C, coeff_one]
  split_ifs <;> simp

def w765249 : Derivation ℚ w260135 w260135 :=
  Derivation.mk'
    { toFun := v608009
      map_add' := fun a b => by ext n : 1; simp [w991419]
      map_smul' := fun q a => by ext n : 1; simp [w991419] }
    (fun a b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm b]
      ext n : 1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, w991419, coeff_mul, coeff_add, map_sum,
        derivative_mul, Finset.sum_add_distrib]
      rw [add_comm])

def w045826 : Derivation ℚ w260135 w260135 := (derivative' : Derivation ℚ[X] w260135 w260135).restrictScalars ℚ

theorem w219924 (g : w260135) : w045826 g = derivative g := rfl

def v973109 (d : Derivation ℚ w260135 w260135) : Derivation ℚ E E :=
  (((Algebra.linearMap w260135 E).compDer d).liftKaehlerDifferential.liftBaseChange E ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ w260135 E).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ E)

theorem w352573 (d : Derivation ℚ w260135 w260135) (g : w260135) : v973109 d (ι g) = ι (d g) := by
  simp [v973109, ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def v288850 (f : w260135) : Derivation ℚ E E :=
  v973109 w765249 - (ι (v608009 f) / ι (derivative f)) • v973109 w045826

theorem w772636 (f g : w260135) :
    v288850 f (ι g) = ι (v608009 g) - ι (v608009 f) / ι (derivative f) * ι (derivative g) := by
  simp [v288850, w352573, w765249, w219924]

end Construction

theorem w445358 {a₁ a₂ : Algebra ℚ E} {m₁ m₂ : Module ℚ E}
    (D : @Derivation ℚ E E _ _ _ a₁ _ m₁) :
    ∃ D' : @Derivation ℚ E E _ _ _ a₂ _ m₂, ∀ z, D' z = D z := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

def w599111 (D : Derivation ℚ E E) : IntermediateField ℚ E where
  carrier := {z | D z = 0}
  mul_mem' {a b} ha hb := by simp_all [D.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := D.map_zero
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a ha := by simp_all [D.leibniz_inv]

theorem w787316 (D : Derivation ℚ E E) (k : IntermediateField ℚ E)
    (hk : ∀ c ∈ k, D c = 0) {z : E} (hz : IsAlgebraic k z) : D z = 0 := by
  let D' : Derivation k E E := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c a => by simp [Algebra.smul_def, D.leibniz, hk c c.2] }
    (fun a b => D.leibniz a b)
  have h := D'.map_aeval (minpoly k z) z
  rw [minpoly.aeval, D'.map_zero, smul_eq_mul] at h
  have hsep : aeval z (derivative (minpoly k z)) ≠ 0 :=
    (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k z)
  exact (mul_eq_zero.mp h.symm).resolve_left hsep

theorem w008096 : Algebra.trdeg ℚ E = 2 := by
  have : FaithfulSMul w260135 E :=
    (faithfulSMul_iff_algebraMap_injective w260135 E).mpr (IsFractionRing.injective w260135 E)
  have h1 : Algebra.trdeg ℚ w260135 = 2 := by
    rw [← trdeg_add_eq ℚ ℚ[X] (A := w260135), Polynomial.trdeg_of_isDomain,
      Polynomial.trdeg_of_isDomain]
    norm_num
  have h2 : Algebra.trdeg w260135 E = 0 := by
    have := IsLocalization.isAlgebraic (S := E) (nonZeroDivisors w260135)
    exact trdeg_eq_zero
  have : @IsScalarTower ℚ w260135 E _ Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [← trdeg_add_eq ℚ w260135 (A := E), h1, h2, add_zero]

theorem w132783 (f : w260135) (hf : ι (derivative f) ≠ 0) : Transcendental ℚ (ι f) := by
  intro h
  obtain ⟨w157196, w215061⟩ := w445358 (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (v973109 w045826)
  have h0 := w787316 w157196 ⊥
    (fun c hc => by obtain ⟨q, rfl⟩ := mem_bot.mp hc; exact Derivation.map_algebraMap _ q)
    (h.extendScalars (algebraMap ℚ (⊥ : IntermediateField ℚ E)).injective)
  rw [w215061, w352573] at h0
  exact hf h0

end w996916

open w996916 in
theorem w658798 : w996916 := by
  intro f hf hc
  have hfy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have w965041 : ι (derivative f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr hfy
  obtain ⟨D, w065424⟩ := w445358 (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (v288850 f)
  have hD : ∀ g, D (ι g) * ι (derivative f) = ι (v608009 g * derivative f - derivative g * v608009 f) := by
    intro g
    rw [w065424, w772636]
    have h' := w965041
    simp only [ι, map_sub, map_mul] at h' ⊢
    field_simp
  have hDf : D (ι f) = 0 := by
    have : D (ι f) * ι (derivative f) = 0 := by
      rw [hD f]
      simp [ι, mul_comm]
    exact (mul_eq_zero.mp this).resolve_right w965041
  have w252782 : D (ι (C X)) = 1 := by
    rw [w065424, w772636, w569272, derivative_C]
    simp [ι]
  have w441061 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := by
    intro z
    constructor
    · intro hz
      by_contra hnot
      have w385866 : ¬ IsAlgebraic ℚ⟮ι f⟯ z := fun h => hnot (hc z h)
      have w399561 : Algebra.adjoin ℚ (Set.range fun _ : Unit => ι f) ≤ ℚ⟮ι f⟯.toSubalgebra :=
        Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact mem_adjoin_simple_self ℚ (ι f))
      have hind : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim z fun _ => ι f) :=
        AlgebraicIndependent.option_iff.mpr
          ⟨algebraicIndependent_unique_type_iff.mpr (w132783 f w965041),
            fun h => w385866 (h.tower_top_of_subalgebra_le w399561)⟩
      have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [w008096]; simp)
      have halg := hb.isAlgebraic
      have hle : Algebra.adjoin ℚ (Set.range fun o : Option Unit => o.elim z fun _ => ι f) ≤
          (w599111 D).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨o, rfl⟩
        cases o
        exacts [hz, hDf]
      have h0 := w787316 D (w599111 D) (fun c hc => hc)
        ((Algebra.IsAlgebraic.isAlgebraic (ι (C X))).tower_top_of_subalgebra_le hle)
      rw [w252782] at h0
      exact one_ne_zero h0
    · intro hz
      exact (adjoin_simple_le_iff.mpr hDf : ℚ⟮ι f⟯ ≤ w599111 D) hz
  exact ⟨D, w252782, hD, w441061⟩

end w439130.v648205.w308999
