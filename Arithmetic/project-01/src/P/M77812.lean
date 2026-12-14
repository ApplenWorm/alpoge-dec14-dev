module
public import P.M46236

@[expose] public section

noncomputable section
namespace w439130.w364882.Order
open MvPolynomial w439130.V.w618655

section w052580
variable (E : w198150)

def tov893965 : (MvPolynomial E.τ ℚ) →ₐ[ℚ] gen E.y :=
  aeval fun i => ⟨E.y i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

theorem w894761 (a : (MvPolynomial E.τ ℚ)) : (tov893965 E a : E.K) = aeval E.y a := by
  change (gen E.y).val (tov893965 E a) = _
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp [tov893965]

theorem w574865 : Function.Injective (tov893965 E) := fun a b h =>
  algebraicIndependent_iff_injective_aeval.mp E.indep (by rw [← w894761, ← w894761, h])

def w822201 : FractionRing (MvPolynomial E.τ ℚ) →+* gen E.y :=
  IsFractionRing.lift (g := (tov893965 E).toRingHom) (w574865 E)

theorem w911021 (a : (MvPolynomial E.τ ℚ)) :
    w822201 E (algebraMap _ (FractionRing (MvPolynomial E.τ ℚ)) a) = tov893965 E a :=
  IsFractionRing.lift_algebraMap _ _

theorem w199203 : Function.Surjective (w822201 E) := by
  intro f
  let S : Subfield E.K := ((gen E.y).val.toRingHom.comp (w822201 E)).fieldRange
  let M : IntermediateField ℚ E.K := S.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem S q
  have hle : gen E.y ≤ M := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    refine ⟨algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (X i), ?_⟩
    simp [w911021, w894761])
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp (hle f.2)
  exact ⟨a, Subtype.ext ha⟩

def w330216 : FractionRing (MvPolynomial E.τ ℚ) ≃+* gen E.y :=
  RingEquiv.ofBijective (w822201 E) ⟨(w822201 E).injective, w199203 E⟩

theorem w887623 (q : FractionRing (MvPolynomial E.τ ℚ)) : w330216 E q = w822201 E q := rfl

theorem v684901 (hTR : w804803) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (w978860 E.y) (Set.range z))
    (w811480 : ∀ l, z l ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (w978860 E.y) x → aeval E.y D * x ∈ O) {x : E.K} (hx : x ∈ O) :
    (∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
      ∀ w ∈ O, ∀ i, ∃ c ∈ w978860 E.y, w960078 E θ (x * w) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  classical
  have w764786 : ∀ v ∈ O, v ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := fun v w573381 => by
    obtain ⟨a, ha, rfl⟩ := (w702140 hO).mp w573381
    exact sum_mem fun k _ => mul_mem
      (IntermediateField.algebraMap_mem _ (⟨a k, w269882 (ha k)⟩ : gen E.y)) (w811480 k)
  let iA : Algebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (tov893965 E).toRingHom).toAlgebra
  let w768789 : Algebra (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (w330216 E).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (tov893965 E a) = algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (w822201 E (algebraMap _ _ a))
    rw [w911021]
  have : FiniteDimensional (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := by
    have b := (IntermediateField.adjoin.powerBasis hθ).basis.mapCoeffs (w330216 E).symm (fun c v => by
      change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (w330216 E ((w330216 E).symm c)) * v = c • v
      rw [RingEquiv.apply_symm_apply, Algebra.smul_def])
    exact Module.Finite.of_basis b
  have w729648 : aeval E.y (map (algebraMap ℤ ℚ) D) = aeval E.y D := aeval_map_algebraMap (R := ℤ) (A := ℚ) _ _
  have w008639 : map (algebraMap ℤ ℚ) D ≠ 0 := fun h =>
    hD0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have w239453 : ∀ (a : (MvPolynomial E.τ ℚ)) (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), ((a • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) = aeval E.y a * v := fun a v => by
    rw [Algebra.smul_def, MulMemClass.coe_mul]
    change ((tov893965 E a : gen E.y) : E.K) * v = _
    rw [w894761]
  let w720879 : Subalgebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) :=
    { carrier := {v | (v : E.K) ∈ O}
      mul_mem' := fun {a b} ha hb => by simpa using O.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by simpa using O.add_mem ha hb
      algebraMap_mem' := fun a => by
        change ((tov893965 E a : gen E.y) : E.K) ∈ O
        rw [w894761]
        exact w132469 hO (w523950 a) }
  have hFG : w720879.toSubmodule.FG := by
    refine ⟨Finset.univ.image fun l => (⟨z l, w811480 l⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v w573381
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at w573381
      obtain ⟨l, rfl⟩ := w573381
      change z l ∈ O
      rw [← SetLike.mem_coe, hO]
      exact Submodule.subset_span ⟨l, rfl⟩
    · intro v w573381
      change (v : E.K) ∈ O at w573381
      obtain ⟨a, ha, hva⟩ := (w702140 hO).mp w573381
      choose c hc using fun k => w298428 (ha k)
      have hv' : v = ∑ k, c k • (⟨z k, w811480 k⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) := by
        apply Subtype.ext
        rw [hva]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [w239453, hc]
      rw [hv']
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have w642536 : ∀ v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (MvPolynomial E.τ ℚ) v → map (algebraMap ℤ ℚ) D • v ∈ w720879 := fun v w573381 => by
    change ((map (algebraMap ℤ ℚ) D • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) ∈ O
    rw [w239453, w729648]
    refine hint v v.2 ?_
    obtain ⟨p, w527694, hpe⟩ := w573381
    let φ : (MvPolynomial E.τ ℚ) →ₐ[ℚ] w978860 E.y := (aeval E.y).codRestrict (w978860 E.y) w523950
    refine ⟨p.map φ.toRingHom, w527694.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (w978860 E.y) E.K).comp φ.toRingHom = (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K).comp (algebraMap (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) :=
      RingHom.ext fun a => by
        change aeval E.y a = ((tov893965 E a : gen E.y) : E.K)
        rw [w894761]
    have h := congrArg (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K) hpe
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp] at h
    exact h
  have key := hTR E.τ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) w720879 (map (algebraMap ℤ ℚ) D) hFG w008639 w642536 ⟨x, w764786 x hx⟩ (show _ ∈ w720879 from hx)
  have hL : (⟨x, w764786 x hx⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) ∈ w008211 w720879 (map (algebraMap ℤ ℚ) D) ↔
      ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u := by
    constructor
    · rintro ⟨-, n, u, hu, hxu⟩
      refine ⟨n, u, hu, ?_⟩
      have h := congrArg (fun v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) => (v : E.K)) hxu
      simp only [SubmonoidClass.coe_pow] at h
      rw [h, w239453, w729648]
    · rintro ⟨n, u, hu, hxu⟩
      refine ⟨hx, n, ⟨u, w764786 u hu⟩, hu, Subtype.ext ?_⟩
      rw [SubmonoidClass.coe_pow, w239453, w729648]
      exact hxu
  have w428092 : ∀ q r : FractionRing (MvPolynomial E.τ ℚ), q = r ↔ ((w330216 E q : gen E.y) : E.K) = ((w330216 E r : gen E.y) : E.K) :=
    fun q r => ⟨fun h => by rw [h], fun h => (w330216 E).injective (Subtype.ext h)⟩
  have halg : ∀ a : (MvPolynomial E.τ ℚ), ((w330216 E (algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) a) : gen E.y) : E.K) = aeval E.y a :=
    fun a => by rw [w887623, w911021, w894761]
  have w500537 : ∀ (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) (i : E.τ), (∃ c : (MvPolynomial E.τ ℚ), Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v *
      algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (pderiv i (map (algebraMap ℤ ℚ) D)) =
        algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (map (algebraMap ℤ ℚ) D * c)) ↔
      ∃ c ∈ w978860 E.y, w960078 E θ v * aeval E.y (pderiv i D) = aeval E.y D * c := by
    intro v i
    have w592256 : ((w330216 E (Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v) : gen E.y) : E.K) = w960078 E θ v := by
      rw [Algebra.trace_eq_of_ringEquiv (w330216 E) rfl, w461273]
    have hpd : aeval E.y (pderiv i (map (algebraMap ℤ ℚ) D)) = aeval E.y (pderiv i D) := by
      rw [pderiv_map, aeval_map_algebraMap]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨aeval E.y c, w523950 c, ?_⟩
      have h := (w428092 _ _).mp hc
      simp only [map_mul, IntermediateField.coe_mul, w592256, halg] at h
      rw [hpd, w729648] at h
      exact h
    · rintro ⟨c, hc, hce⟩
      obtain ⟨c', rfl⟩ := w298428 hc
      refine ⟨c', (w428092 _ _).mpr ?_⟩
      simp only [map_mul, IntermediateField.coe_mul, w592256, halg]
      rw [hpd, w729648]
      exact hce
  rw [← hL, key]
  constructor
  · intro h w hw i
    exact (w500537 _ i).mp (h ⟨w, w764786 w hw⟩ hw i)
  · intro h v w573381 i
    exact (w500537 _ i).mpr (h v w573381 i)

end w052580

end w439130.w364882.Order
