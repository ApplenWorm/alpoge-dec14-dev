import P.M35447

noncomputable section

namespace w439130.w902588.w647378.w830772

open TrivSqZeroExt

section w933120

variable {L E : Type} [Field L] [Field E] [Algebra L E]

theorem w787316 [CharZero L] (D : Derivation ℤ E E)
    (hD : ∀ c, D (algebraMap L E c) = 0) {x : E} (hx : IsAlgebraic L x) : D x = 0 := by
  let D' : Derivation L E E := Derivation.mk'
    { toFun := D
      map_add' := fun a b => map_add D a b
      map_smul' := fun c z => by
        change D (c • z) = c • D z
        rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, hD, smul_zero, add_zero, smul_eq_mul] }
    (fun a b => D.leibniz a b)
  have hsep : (minpoly L x).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)
  have h := D'.map_aeval (minpoly L x) x
  rw [minpoly.aeval, map_zero] at h
  have w713276 := hsep.aeval_derivative_ne_zero (minpoly.aeval L x)
  exact (smul_eq_zero.mp h.symm).resolve_left w713276

theorem w090513 (D : Derivation ℤ E E) (s : Set E)
    (hL : ∀ c, D (algebraMap L E c) = 0) (hs : ∀ z ∈ s, D z = 0) {x : E}
    (hx : x ∈ IntermediateField.adjoin L s) : D x = 0 := by
  let F : IntermediateField L E :=
    { carrier := {z | D z = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a * b) = 0
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := hL
      inv_mem' := fun a (ha : D a = 0) => by
        change D a⁻¹ = 0
        rw [D.leibniz_inv, ha, smul_zero] }
  exact (IntermediateField.adjoin_le_iff.mpr hs : IntermediateField.adjoin L s ≤ F) hx

end w933120

theorem v230108 {S T : Type} [Field S] [Field T] [Algebra S T] [Algebra.FormallyEtale S T]
    (D₀ : Derivation ℤ S T) : ∃ D : Derivation ℤ T T, ∀ s, D (algebraMap S T s) = D₀ s := by
  let l : TensorProduct S T (KaehlerDifferential ℤ S) →ₗ[T] T :=
    D₀.liftKaehlerDifferential.liftBaseChange T
  refine ⟨(l ∘ₗ (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ S T).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℤ T), fun s => ?_⟩
  simp [l, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

section Twist

variable {K E : Type} [Field K] [Field E] [Algebra K E]

def v224228 (d : Derivation ℤ K E) : K →+* TrivSqZeroExt E E where
  toFun c := inl (algebraMap K E c) + inr (d c)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, add_zero, map_mul]
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, add_zero, zero_add,
        smul_eq_mul, op_smul_eq_mul, Derivation.leibniz, Algebra.smul_def]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp]
theorem w990623 (d : Derivation ℤ K E) (c : K) : (v224228 d c).fst = algebraMap K E c := by
  simp only [v224228, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, fst_inl, fst_inr, add_zero]

@[simp]
theorem w416582 (d : Derivation ℤ K E) (c : K) : (v224228 d c).snd = d c := by
  simp only [v224228, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl, snd_inr, zero_add]

end Twist

section Extension

variable {K E : Type} [Field K] [Field E] [Algebra K E]

def w986286 (d : Derivation ℤ K E) {ι : Type} (y v : ι → E) :
    MvPolynomial ι K →+* TrivSqZeroExt E E :=
  MvPolynomial.eval₂Hom (v224228 d) fun i => inl (y i) + inr (v i)

theorem w686999 (d : Derivation ℤ K E) {ι : Type} (y v : ι → E) (p : MvPolynomial ι K) :
    (w986286 d y v p).fst = MvPolynomial.aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [w986286]
  | add p q hp hq => rw [map_add, fst_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, fst_mul, hp, map_mul, MvPolynomial.aeval_X]
    simp [w986286]

theorem w956345 (d : Derivation ℤ K E) {ι : Type} {y : ι → E}
    (hy : AlgebraicIndependent K y) (v : ι → E) (p : nonZeroDivisors (MvPolynomial ι K)) :
    IsUnit (w986286 d y v p) := by
  rw [isUnit_iff_isUnit_fst, w686999, isUnit_iff_ne_zero]
  intro h
  exact nonZeroDivisors.coe_ne_zero p
    (algebraicIndependent_iff_injective_aeval.1 hy (h.trans (map_zero _).symm))

def w820697 (d : Derivation ℤ K E) {ι : Type} {y : ι → E} (hy : AlgebraicIndependent K y)
    (v : ι → E) : IntermediateField.adjoin K (Set.range y) →+* TrivSqZeroExt E E :=
  (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι K))
    (S := FractionRing (MvPolynomial ι K)) (w956345 d hy v)).comp
    hy.reprField.toRingHom

theorem w235266 (d : Derivation ℤ K E) {ι : Type} {y : ι → E}
    (hy : AlgebraicIndependent K y) (v : ι → E) (p : MvPolynomial ι K) (m)
    (hm : hy.aevalEquivField (algebraMap _ _ p) = m) :
    w820697 d hy v m = w986286 d y v p := by
  rw [← hm]
  simp [w820697, AlgebraicIndependent.reprField, IsLocalization.lift_eq]

theorem w707682 (d : Derivation ℤ K E) {ι : Type} {y : ι → E}
    (hy : AlgebraicIndependent K y) (v : ι → E) (m) : (w820697 d hy v m).fst = m := by
  have key : ∀ z, (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι K))
      (S := FractionRing (MvPolynomial ι K)) (w956345 d hy v) z).fst =
      IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 hy) z := by
    intro z
    have h := IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι K))
      (j := (fstHom E E E).toRingHom.comp (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι K))
      (S := FractionRing (MvPolynomial ι K)) (w956345 d hy v)))
      (k := IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.2 hy))
      (RingHom.ext fun p => by simp [IsLocalization.lift_eq, w686999])
    exact RingHom.congr_fun h z
  exact (key _).trans (hy.lift_reprField m)

def w095616 (d : Derivation ℤ K E) {ι : Type} {y : ι → E} (hy : AlgebraicIndependent K y)
    (v : ι → E) : Derivation ℤ (IntermediateField.adjoin K (Set.range y)) E :=
  Derivation.mk'
    { toFun := fun m => (w820697 d hy v m).snd
      map_add' := fun a b => by rw [map_add, snd_add]
      map_smul' := fun n a => by rw [map_zsmul, snd_smul, RingHom.id_apply] }
    fun a b => by
      change (w820697 d hy v (a * b)).snd =
        a • (w820697 d hy v b).snd + b • (w820697 d hy v a).snd
      rw [map_mul, snd_mul, w707682, w707682]
      simp only [Algebra.smul_def, op_smul_eq_mul, IntermediateField.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring

theorem w136034 (d : Derivation ℤ K E) {ι : Type} {y : ι → E}
    (hy : AlgebraicIndependent K y) (v : ι → E) (c : K) :
    w095616 d hy v (algebraMap K _ c) = d c := by
  change (w820697 d hy v (algebraMap K _ c)).snd = d c
  rw [w235266 d hy v (MvPolynomial.C c) _ (by ext; simp)]
  simp [w986286]

theorem w310209 (d : Derivation ℤ K E) {ι : Type} {y : ι → E}
    (hy : AlgebraicIndependent K y) (v : ι → E) (i : ι) :
    w095616 d hy v ⟨y i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ = v i := by
  change (w820697 d hy v ⟨y i, _⟩).snd = v i
  rw [w235266 d hy v (MvPolynomial.X i) _ (by ext; simp)]
  simp [w986286]

theorem w678443 [CharZero K] (ι : Type) (y : ι → E)
    (hy : IsTranscendenceBasis K y) (d : Derivation ℤ K E) (v : ι → E) :
    ∃! d' : Derivation ℤ E E, (∀ c, d' (algebraMap K E c) = d c) ∧ ∀ i, d' (y i) = v i := by
  let M := IntermediateField.adjoin K (Set.range y)
  have : CharZero E := (RingHom.charZero_iff (algebraMap K E).injective).mp inferInstance
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have : Algebra.IsAlgebraic M E := hy.isAlgebraic_field
  have : Algebra.FormallyEtale M E := Algebra.FormallyEtale.of_isSeparable M E
  obtain ⟨D, hD⟩ := v230108 (w095616 d hy.1 v)
  have hK : ∀ c, D (algebraMap K E c) = d c := fun c => by
    rw [IsScalarTower.algebraMap_apply K M E c, hD, w136034]
  have hY : ∀ i, D (y i) = v i := fun i => (hD _).trans (w310209 d hy.1 v i)
  refine ⟨D, ⟨hK, hY⟩, fun d' ⟨h1, h2⟩ => ?_⟩
  ext x
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  refine w787316 (L := M) (d' - D) (fun m => ?_) (Algebra.IsAlgebraic.isAlgebraic x)
  refine w090513 (L := K) (d' - D) (Set.range y) (fun c => ?_) ?_ m.2
  · rw [Derivation.sub_apply, h1, hK, sub_self]
  · rintro _ ⟨i, rfl⟩
    rw [Derivation.sub_apply, h2, hY, sub_self]

theorem w115909 [CharZero K] (x : E) :
    IsAlgebraic K x ↔ ∀ d : Derivation ℤ E E, (∀ c, d (algebraMap K E c) = 0) → d x = 0 := by
  classical
  refine ⟨fun hx d hd => w787316 d hd hx, fun h => ?_⟩
  by_contra hx
  have hind : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).mpr hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  obtain ⟨d', ⟨h1, h2⟩, -⟩ := w678443 t ((↑) : t → E) ht 0
    (fun j => if (j : E) = x then 1 else 0)
  have h3 := h2 ⟨x, hxt rfl⟩
  simp only [↓reduceIte] at h3
  exact one_ne_zero (h3.symm.trans (h d' fun c => by rw [h1]; rfl))

end Extension

end w439130.w902588.w647378.w830772

namespace w439130.w902588.w647378

theorem w955734 : w652880 := by
  intro K E _ _ _ _
  exact ⟨fun ι y hy d v => w830772.w678443 ι y hy d v,
    fun x => w830772.w115909 x⟩

end w439130.w902588.w647378
