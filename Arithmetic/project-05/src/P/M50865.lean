module
public import P.M60333
public import P.M82910

@[expose] public section

noncomputable section
namespace w439130.V.w874488.w306470
open MvPolynomial Module w351061

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable (K) in
def v010477 : ℕ → K
  | 0 => 1
  | k + 1 => if h : k < finrank ℚ K then finBasis ℚ K ⟨k, h⟩ else 1

theorem w032479 (k : ℕ) : v010477 K k ≠ 0 := by
  cases k with
  | zero => exact one_ne_zero
  | succ k =>
    simp only [v010477]
    split_ifs
    · exact (finBasis ℚ K).ne_zero _
    · exact one_ne_zero

variable (K n) in
def top : ℕ := finrank ℚ K * (n + 2) + (n + 1)

def v345744 (n b : ℕ) : Fin (n + 2) := ⟨b % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem w872451 (j : Fin (n + 2)) (k : ℕ) : v345744 n (k * (n + 2) + j) = j :=
  Fin.ext (show (k * (n + 2) + (j : ℕ)) % (n + 2) = j by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])

theorem w223200 (j : Fin (n + 2)) (k : ℕ) : (k * (n + 2) + j) / (n + 2) = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem w829730 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : k * (n + 2) + j < top K n + 1 :=
  calc k * (n + 2) + j < k * (n + 2) + (n + 2) := Nat.add_lt_add_left j.isLt _
    _ ≤ finrank ℚ K * (n + 2) + (n + 2) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
    _ = top K n + 1 := by unfold top; ring

section Field

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def gen (b : ℕ) : w902843 F := w031559 F (v010477 K (b / (n + 2))) * w255389 F (v345744 n b)

theorem w467264 (j : Fin (n + 2)) (k : ℕ) : gen F (k * (n + 2) + j) = w031559 F (v010477 K k) * w255389 F j := by
  rw [gen, w223200, w872451]

def w397363 : Subfield (w902843 F) := Subfield.closure (Set.range fun b : Fin (top K n + 1) => gen F b)

instance : CharZero (w397363 F) := (w397363 F).subtype.charZero

theorem w809505 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : w031559 F (v010477 K k) * w255389 F j ∈ w397363 F := by
  rw [← w467264]
  exact Subfield.subset_closure ⟨⟨_, w829730 hk j⟩, rfl⟩

theorem w102092 (i : Fin (n + 2)) : w255389 F i ∈ w397363 F := by
  simpa [v010477] using w809505 F (Nat.zero_le _) i

theorem w765022 (hc : ∀ i, v500975 F i ≠ 0) (c : K) : w031559 F c ∈ w397363 F := by
  have hb : ∀ k : Fin (finrank ℚ K), w031559 F (finBasis ℚ K k) ∈ w397363 F := fun k => by
    have h := w809505 F (Nat.succ_le_of_lt k.isLt) 0
    simpa [v010477, k.isLt, w255389, div_self (hc 0)] using h
  rw [← (finBasis ℚ K).sum_repr c, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (hb k)

def w846178 (i : Fin (n + 2)) : w397363 F := ⟨w255389 F i, w102092 F i⟩

def w529089 (hc : ∀ i, v500975 F i ≠ 0) : K →+* w397363 F := (w031559 F).codRestrict (w397363 F) (w765022 F hc)

def v756376 (b : Fin (top K n + 1)) : w397363 F := ⟨gen F b, Subfield.subset_closure ⟨b, rfl⟩⟩

variable (hc : ∀ i, v500975 F i ≠ 0)
include hc

theorem w463716 (b : Fin (top K n + 1)) : v756376 F b = w529089 F hc (v010477 K (b / (n + 2))) * w846178 F (v345744 n b) := rfl

theorem w326093 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) :
    v756376 F ⟨k * (n + 2) + j, w829730 hk j⟩ = w529089 F hc (v010477 K k) * w846178 F j :=
  Subtype.ext (w467264 F j k)

theorem w629716 : w846178 F 0 = 1 := Subtype.ext (div_self (hc 0))

theorem w660424 (i : Fin (n + 2)) : w846178 F i ≠ 0 := fun h =>
  div_ne_zero (hc i) (hc 0) (congrArg Subtype.val h)

theorem w231775 : v756376 F 0 = 1 := by
  have h := w326093 F hc (Nat.zero_le (finrank ℚ K)) 0
  simp only [zero_mul, Fin.val_zero, add_zero, w629716 F hc, mul_one] at h
  rw [show (0 : Fin (top K n + 1)) = ⟨0, _⟩ from rfl, h]
  simp [v010477]

theorem w369426 (b : Fin (top K n + 1)) : v756376 F b ≠ 0 := by
  rw [w463716 F hc]
  exact mul_ne_zero ((map_ne_zero _).2 (w032479 _)) (w660424 F hc _)

omit hc in
theorem w735276 : Subfield.closure (Set.range (v756376 F)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have hy : (y : w902843 F) ∈ (Subfield.closure (Set.range (v756376 F))).map (w397363 F).subtype := by
    rw [RingHom.map_field_closure, ← Set.range_comp]
    exact y.2
  obtain ⟨y', hy', h⟩ := Subfield.mem_map.1 hy
  rwa [show y' = y from Subtype.ext h] at hy'

theorem w466256 (b : Fin (top K n + 1)) (c : K) :
    w529089 F hc c ∈ Algebra.adjoin ℚ (Set.range fun i => v756376 F i / v756376 F b) := by
  have hγ : v010477 K (b / (n + 2)) ≠ 0 := w032479 _
  have hmem : ∀ k : Fin (finrank ℚ K), w529089 F hc (finBasis ℚ K k) / w529089 F hc (v010477 K (b / (n + 2))) ∈
      Algebra.adjoin ℚ (Set.range fun i => v756376 F i / v756376 F b) := fun k => by
    refine Algebra.subset_adjoin ⟨⟨_, w829730 (k := (k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt) (v345744 n b)⟩, ?_⟩
    simp only
    rw [w326093 F hc (Nat.succ_le_of_lt k.isLt), w463716 F hc b, mul_div_mul_right _ _ (w660424 F hc _)]
    simp [v010477, k.isLt]
  have key : w529089 F hc c = ∑ k, (finBasis ℚ K).repr (c * v010477 K (b / (n + 2))) k •
      (w529089 F hc (finBasis ℚ K k) / w529089 F hc (v010477 K (b / (n + 2)))) := by
    rw [show ∑ k, (finBasis ℚ K).repr (c * v010477 K (b / (n + 2))) k •
        (w529089 F hc (finBasis ℚ K k) / w529089 F hc (v010477 K (b / (n + 2)))) =
        w529089 F hc (∑ k, (finBasis ℚ K).repr (c * v010477 K (b / (n + 2))) k • finBasis ℚ K k) /
          w529089 F hc (v010477 K (b / (n + 2))) by
      rw [map_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [map_rat_smul, smul_div_assoc],
      (finBasis ℚ K).sum_repr, map_mul, mul_div_assoc, div_self ((map_ne_zero _).2 hγ), mul_one]
  rw [key]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem k) _

theorem w009171 (p : MvPolynomial (Fin (n + 2)) K) :
    ((eval₂ (w529089 F hc) (w846178 F) p : w397363 F) : w902843 F) = eval₂ (w031559 F) (w255389 F) p := by
  rw [show ((eval₂ (w529089 F hc) (w846178 F) p : w397363 F) : w902843 F) = (w397363 F).subtype (eval₂ (w529089 F hc) (w846178 F) p) from rfl,
    eval₂_comp_left]
  congr 1

theorem w245153 {d : ℕ} {p : MvPolynomial (Fin (n + 2)) K} (hp : p.IsHomogeneous d) :
    eval₂ (w529089 F hc) (w846178 F) p = 0 ↔ F ∣ p := by
  rw [← w449762 F (hc 0) hp, ← w009171 F hc, ZeroMemClass.coe_eq_zero]

theorem w662777 (hl : pderiv (Fin.last _) F ≠ 0) :
    Function.Injective (eval₂Hom (w529089 F hc) (w846178 F ∘ mid)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : eval₂ (w529089 F hc) (w846178 F) (w475112 p) = 0 := by
    rw [w785643 _ _ (w629716 F hc)]
    exact hp
  have h2 := w218225 hl (w315614 p)
    ((w245153 F hc (w640920 p)).1 h1)
  rw [← w212706 p, h2, map_zero]

theorem w048837 {N : ℕ} (hF : F.IsHomogeneous N) :
    Polynomial.eval₂ (eval₂Hom (w529089 F hc) (w846178 F ∘ mid)) (w846178 F (Fin.last _)) (aeval (w877160 K n) F) = 0 := by
  rw [w879176]
  have h1 : (eval₂Hom (w529089 F hc) (w846178 F ∘ mid)).comp C = w529089 F hc := RingHom.ext fun c => by simp
  have h2 : (Fin.cons 1 (Fin.snoc (fun j => eval₂Hom (w529089 F hc) (w846178 F ∘ mid) (X j)) (w846178 F (Fin.last _))) :
      Fin (n + 2) → w397363 F) = w846178 F := by
    conv_rhs => rw [← w077413 (w846178 F)]
    simp [w629716 F hc, mid]
  rw [h1, h2]
  exact (w245153 F hc hF).2 dvd_rfl

end Field

theorem w712453 {E : Type} [Field E] {_ : Algebra ℚ E} {s : Set E}
    (h : Subfield.closure s = ⊤) : IntermediateField.adjoin ℚ s = ⊤ :=
  eq_top_iff.2 fun y _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ s).toSubfield)).2
    (IntermediateField.subset_adjoin ℚ s) (h ▸ Subfield.mem_top y)

section w603376

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def w087955 : Type := w397363 F

instance : Field (w087955 F) := inferInstanceAs (Field (w397363 F))

instance : CharZero (w087955 F) := inferInstanceAs (CharZero (w397363 F))

def w733844 (i : Fin (n + 2)) : w087955 F := w846178 F i

def w224699 (b : Fin (top K n + 1)) : w087955 F := v756376 F b

def w530179 (hc : ∀ i, v500975 F i ≠ 0) : K →+* w087955 F := w529089 F hc

theorem w782161 : Subfield.closure (Set.range (w224699 F)) = ⊤ := w735276 F

theorem w268920 {ι : Type} [Fintype ι] (g : ι → w087955 F) (D : ι → Derivation ℚ (w087955 F) (w087955 F))
    (y : w087955 F) : (∑ j, g j • D j) y = ∑ j, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, g j • D j), map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

variable (hc : ∀ i, v500975 F i ≠ 0)
include hc

theorem w278535 : w733844 F 0 = 1 := w629716 F hc

theorem w561977 (b : Fin (top K n + 1)) : w224699 F b = w530179 F hc (v010477 K (b / (n + 2))) * w733844 F (v345744 n b) := rfl

theorem w979536 (d : Derivation ℚ (w087955 F) (w087955 F)) (c : K) : d (w530179 F hc c) = 0 := by
  have hy : IsIntegral ℚ (w530179 F hc c) := (Algebra.IsIntegral.isIntegral c).map (w530179 F hc).toRatAlgHom
  have hsep : (minpoly ℚ (w530179 F hc c)).Separable := (minpoly.irreducible hy).separable
  have h0 := d.map_aeval (minpoly ℚ (w530179 F hc c)) (w530179 F hc c)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ _))

theorem w996701 {N : ℕ} (hF : F.IsHomogeneous N) (hF0 : F ≠ 0) (hl : pderiv (Fin.last _) F ≠ 0) :
    ∃ w107538 : Basis (Fin n) (w087955 F) (Derivation ℚ (w087955 F) (w087955 F)),
      ∀ i j : Fin n, w107538 j (w733844 F (mid i)) = if i = j then 1 else 0 := by
  letI : Algebra K (w087955 F) := (w530179 F hc).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) (w087955 F) := (eval₂Hom (w530179 F hc) (w733844 F ∘ mid)).toAlgebra
  have w428092 : ∀ p, algebraMap (MvPolynomial (Fin n) K) (w087955 F) p = eval₂ (w530179 F hc) (w733844 F ∘ mid) p :=
    fun _ => rfl
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) (w087955 F) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [w428092, MvPolynomial.algebraMap_eq, eval₂_C]
    rfl
  haveI : IsScalarTower ℚ K (w087955 F) := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (w087955 F)), eq_ratCast (algebraMap ℚ K), RingHom.algebraMap_toAlgebra,
      map_ratCast]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (w087955 F)) := w662777 F hc hl
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) (w087955 F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  letI : Algebra (FractionRing (MvPolynomial (Fin n) K)) (w087955 F) := FractionRing.liftAlgebra _ _
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (w087955 F) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  haveI : CharZero (FractionRing (MvPolynomial (Fin n) K)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) K)) (w087955 F)).charZero
  have hQ : ∀ p, algebraMap (FractionRing (MvPolynomial (Fin n) K)) (w087955 F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p) = eval₂ (w530179 F hc) (w733844 F ∘ mid) p := fun p =>
    (IsScalarTower.algebraMap_apply _ (FractionRing (MvPolynomial (Fin n) K)) (w087955 F) p).symm
  have hι : ∀ c, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (w530179 F hc c) := fun c => by
    rw [show w530179 F hc c = algebraMap (FractionRing (MvPolynomial (Fin n) K)) (w087955 F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (C c)) by rw [hQ, eval₂_C]]
    exact isIntegral_algebraMap
  have hz : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (w733844 F i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [w278535 F hc]
      exact isIntegral_one
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last]
        have halg : IsAlgebraic (MvPolynomial (Fin n) K) (w733844 F (Fin.last _)) :=
          ⟨_, w812390 hF hF0, by rw [Polynomial.aeval_def]; exact w048837 F hc hF⟩
        exact (halg.extendScalars (IsFractionRing.injective _ _)).isIntegral
      · rw [Fin.succ_castSucc, show w733844 F j.succ.castSucc = algebraMap (FractionRing (MvPolynomial (Fin n) K))
          (w087955 F) (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (X j)) by rw [hQ, eval₂_X]; rfl]
        exact isIntegral_algebraMap
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) K)) (w087955 F) := ⟨fun y => by
    have hS : ∀ x ∈ Set.range (w224699 F), IsIntegral (FractionRing (MvPolynomial (Fin n) K)) x := by
      rintro _ ⟨b, rfl⟩
      rw [w561977 F hc]
      exact (hι _).mul (hz _)
    have hy : y ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K)) (Set.range (w224699 F)) :=
      (Subfield.closure_le (t := (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K))
        (Set.range (w224699 F))).toSubfield)).2 (IntermediateField.subset_adjoin _ _)
        (w782161 F ▸ Subfield.mem_top y)
    exact ((IntermediateField.isAlgebraic_adjoin hS).isAlgebraic ⟨y, hy⟩).algHom (IntermediateField.val _)⟩
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  haveI : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) K)) (w087955 F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (w087955 F) :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (w087955 F)
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (MvPolynomial (Fin n) K) (w087955 F)
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis K (Fin n))
  have w108647 : ∀ j, b j = KaehlerDifferential.D K (w087955 F) (w733844 F (mid j)) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, w428092,
      eval₂_X]
    rfl
  let D : Fin n → Derivation ℚ (w087955 F) (w087955 F) := fun i =>
    Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D K (w087955 F)))
  have hD : ∀ i j, D j (w733844 F (mid i)) = if i = j then 1 else 0 := fun i j => by
    change b.coord j (KaehlerDifferential.D K (w087955 F) (w733844 F (mid i))) = _
    rw [← w108647, b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent (w087955 F) D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ (w087955 F) (w087955 F) => d (w733844 F (mid i))) hg
    simpa [w268920, hD] using h
  have w217862 : ⊤ ≤ Submodule.span (w087955 F) (Set.range D) := by
    intro d _
    have hd' : ∀ i, (d - ∑ j, d (w733844 F (mid j)) • D j) (w733844 F (mid i)) = 0 := fun i => by
      simp [w268920, hD]
    let d' : Derivation ℚ (w087955 F) (w087955 F) := d - ∑ j, d (w733844 F (mid j)) • D j
    let w635076 : Derivation K (w087955 F) (w087955 F) := Derivation.mk'
      { toFun := d'
        map_add' := fun a a' => map_add d' a a'
        map_smul' := fun c y => by
          change d' (algebraMap K (w087955 F) c * y) = algebraMap K (w087955 F) c * d' y
          rw [Derivation.leibniz, RingHom.algebraMap_toAlgebra, w979536 F hc, smul_zero, add_zero,
            smul_eq_mul] }
      (fun a a' => d'.leibniz a a')
    have hK : w635076.liftKaehlerDifferential = 0 := b.ext fun j => by
      rw [w108647, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
      exact hd' j
    have h0 : d - ∑ j, d (w733844 F (mid j)) • D j = 0 := Derivation.ext fun y => by
      have h := LinearMap.congr_fun hK (KaehlerDifferential.D K (w087955 F) y)
      rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
      exact h
    rw [sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Basis.mk hli w217862, fun i j => by rw [Basis.mk_apply]; exact hD i j⟩

def v908891 (w107538 : Basis (Fin n) (w087955 F) (Derivation ℚ (w087955 F) (w087955 F))) : Pair where
  K := w087955 F
  M := top K n
  x := w224699 F
  x_zero := w231775 F hc
  x_ne := w369426 F hc
  w501751 := w712453 (w782161 F)
  n := n
  w107538 := w107538
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def v452872 (w107538 : Basis (Fin n) (w087955 F) (Derivation ℚ (w087955 F) (w087955 F)))
    (w197245 : ∀ i j : Fin n, w107538 j (w733844 F (mid i)) = if i = j then 1 else 0) : v827334 (v908891 F hc w107538) F where
  ι := w530179 F hc
  z := w733844 F
  z_zero := w278535 F hc
  e := fun b => v345744 n b
  γ := fun b => v010477 K (b / (n + 2))
  w265309 := Fin.ext (by simp [v345744])
  w734224 := w561977 F hc
  w069986 := fun i => ⟨⟨i, (by simpa using w829730 (K := K) (n := n) (Nat.zero_le _) i : (i : ℕ) < top K n + 1)⟩,
    Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  w509576 := fun b c => w466256 F hc b c
  empty := fun _ => rfl
  w630204 := fun _ _ hp => w245153 F hc hp
  dual := w197245

end w603376

end w439130.V.w874488.w306470

namespace w439130.V.w874488
open w306470 MvPolynomial

theorem w392156 : w649720 := by
  intro K _ _ n N F hN hF hP hl
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hc : ∀ i, v500975 F i ≠ 0 := w025635 F hN hF hP.ne_zero
  obtain ⟨w107538, w197245⟩ := w996701 F hc hF hP.ne_zero hl
  refine ⟨v908891 F hc w107538, rfl, ?_⟩
  have hcast : ∀ h : n + 2 = n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [show (Fin.cast h : Fin (n + 2) → Fin (n + 2)) = id from funext fun i => Fin.ext rfl, rename_id]
    rfl
  show Nonempty (v827334 (v908891 F hc w107538) (rename (Fin.cast (rfl : n + 2 = n + 2)) F))
  rw [hcast]
  exact ⟨v452872 F hc w107538 w197245⟩

end w439130.V.w874488
