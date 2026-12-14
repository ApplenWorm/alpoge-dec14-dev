import Mathlib
import P.M24674
import P.M49818
import P.M38568

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w453161

open Polynomial w733392.E

abbrev w734571 (z : ℕ) : Type := {i : Fin 10 // i.val < z}

abbrev w860995 (z : ℕ) : Type := {i : w734571 z // i.1.val + 1 < z}

noncomputable def w250660 {w871030 : Type} [Field w871030] (z : ℕ) (η : Fin 10 → w871030) :
    MvPolynomial (w734571 z) ℤ →ₐ[ℤ] w871030 :=
  MvPolynomial.aeval fun i => η i.1

noncomputable def w381933 (z : ℕ) : Subring (MvPolynomial (w734571 z) ℤ) :=
  (MvPolynomial.rename (R := ℤ) (Subtype.val : w860995 z → w734571 z)).range.toSubring

theorem w467955 {R w871030 ι' S : Type} [CommRing R] [Field w871030] [Algebra R w871030] [SetLike S w871030]
    [SubringClass S w871030] (T : S)
    (x : ι' → w871030) (hx : ∀ i, x i ∈ T) (p : MvPolynomial ι' R)
    (hC : ∀ r : R, algebraMap R w871030 r ∈ T) : MvPolynomial.aeval x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hx i)

theorem w719470 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030)
    (hAI : AlgebraicIndependent ℚ (fun i : w734571 z => η i.1)) : Function.Injective (w250660 z η) := by
  intro a b hab
  have h1 := (algebraicIndependent_iff_injective_aeval.1 hAI)
  have h2 : ∀ p : MvPolynomial (w734571 z) ℤ,
      w250660 z η p = MvPolynomial.aeval (fun i : w734571 z => η i.1)
        (MvPolynomial.map (algebraMap ℤ ℚ) p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap]; rfl
  rw [h2, h2] at hab
  exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (h1 hab)

theorem w206760 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030) (i : Fin 10)
    (hi : i.val + 1 < z) : η i ∈ w943568 z η :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

theorem w079748 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030)
    (w : Fin 10) (hw : w.val + 1 = z) (x : MvPolynomial (w734571 z) ℤ) :
    w250660 z η x ∈ Algebra.adjoin (w943568 z η) {η w} := by
  refine w467955 (R := ℤ) (Algebra.adjoin (w943568 z η) {η w}) _ (fun i => ?_) x
    (fun r => by rw [eq_intCast]; exact intCast_mem _ r)
  by_cases hi : i.1.val + 1 < z
  · exact Subalgebra.algebraMap_mem _ (⟨η i.1, w206760 z η i.1 hi⟩ : w943568 z η)
  · have : i.1 = w := Fin.ext (by have := i.2; omega)
    rw [this]; exact Algebra.self_mem_adjoin_singleton _ _

theorem w686244 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030)
    (d : MvPolynomial (w734571 z) ℤ) (hd : d ∈ w381933 z) : w250660 z η d ∈ w943568 z η := by
  have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : w860995 z → w734571 z)).range := hd
  obtain ⟨d', rfl⟩ := hd'
  rw [w250660, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
  have h1 : ∀ i : w860995 z, ((fun i : w734571 z => η i.1) ∘ Subtype.val) i ∈ w943568 z η :=
    fun i => w206760 z η i.1.1 i.2
  have h2 : ∀ r : ℤ, algebraMap ℤ w871030 r ∈ w943568 z η := fun r => by
    rw [eq_intCast]; exact intCast_mem _ r
  exact w467955 (R := ℤ) (S := IntermediateField ℚ w871030) (w943568 z η) _ h1 d' h2

def w749958 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030) : Set w871030 :=
  {k | ∃ d ∈ w381933 z, ∃ x ∈ w381933 z, w250660 z η d ≠ 0 ∧ w250660 z η x = w250660 z η d * k}

noncomputable def w288856 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030) :
    IntermediateField ℚ w871030 where
  carrier := w749958 z η
  mul_mem' := by
    rintro a b ⟨d1, w110546, x1, hx1, w099620, h1⟩ ⟨d2, w469865, w838305, hx2, w347446, h2⟩
    refine ⟨d1 * d2, (w381933 z).mul_mem w110546 w469865, x1 * w838305, (w381933 z).mul_mem hx1 hx2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero w099620 w347446
    · rw [map_mul, map_mul, h1, h2]; ring
  one_mem' := ⟨1, (w381933 z).one_mem, 1, (w381933 z).one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨d1, w110546, x1, hx1, w099620, h1⟩ ⟨d2, w469865, w838305, hx2, w347446, h2⟩
    refine ⟨d1 * d2, (w381933 z).mul_mem w110546 w469865, x1 * d2 + w838305 * d1,
      (w381933 z).add_mem ((w381933 z).mul_mem hx1 w469865) ((w381933 z).mul_mem hx2 w110546), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero w099620 w347446
    · rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  zero_mem' := ⟨1, (w381933 z).one_mem, 0, (w381933 z).zero_mem, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.den : MvPolynomial (w734571 z) ℤ), natCast_mem (w381933 z) _,
      (r.num : MvPolynomial (w734571 z) ℤ), intCast_mem (w381933 z) _, ?_, ?_⟩
    · rw [map_natCast]; exact_mod_cast r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast]
      have hd : (r.den : w871030) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      field_simp
  inv_mem' := by
    rintro k ⟨d, hd, x, hx, w579870, h⟩
    by_cases hk : k = 0
    · rw [hk, inv_zero]; exact ⟨1, (w381933 z).one_mem, 0, (w381933 z).zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, d, hd, ?_, ?_⟩
      · rw [h]; exact mul_ne_zero w579870 hk
      · rw [h]; field_simp

theorem w480737 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030)
    (k : w871030) (hk : k ∈ w943568 z η) :
    ∃ d ∈ w381933 z, ∃ x ∈ w381933 z, w250660 z η d ≠ 0 ∧ w250660 z η x = w250660 z η d * k := by
  have hle : w943568 z η ≤ w288856 z η := by
    rw [w943568, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val + 1 < z := hi
    refine ⟨1, (w381933 z).one_mem, MvPolynomial.rename Subtype.val
      (MvPolynomial.X (⟨⟨i, by omega⟩, hi'⟩ : w860995 z)), ⟨_, rfl⟩, by simp, ?_⟩
    simp [w250660]
  exact hle hk

theorem w547686 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030)
    (w : Fin 10) (hw : w.val + 1 = z) (hfin : FiniteDimensional (w215002 z η) w871030) :
    FiniteDimensional (IntermediateField.adjoin (w943568 z η) {η w}) w871030 := by
  set E := IntermediateField.adjoin (w943568 z η) {η w}
  have hle : w215002 z η ≤ E.restrictScalars ℚ := by
    rw [w215002, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    change η i ∈ E
    by_cases hi' : i.val + 1 < z
    · exact E.algebraMap_mem (⟨η i, w206760 z η i hi'⟩ : w943568 z η)
    · have : i = w := Fin.ext (by simp [w009923] at hi; omega)
      rw [this]; exact IntermediateField.mem_adjoin_simple_self _ _
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (w215002 z η) (E.restrictScalars ℚ) w871030 := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ℚ) w871030 :=
    Module.Finite.of_restrictScalars_finite (w215002 z η) _ w871030
  exact h2


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w830424 {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030)
    (w : Fin 10) (hw : w.val + 1 = z)
    (hAI : AlgebraicIndependent ℚ (fun i : w734571 z => η i.1))
    (hfin : FiniteDimensional (w215002 z η) w871030)
    (P : (MvPolynomial (w734571 z) ℤ)[X]) (hP : Irreducible P) (w795580 : 1 ≤ P.natDegree) (φ : w871030)
    (hφ : (P.map (w250660 z η).toRingHom).eval φ = 0) (N : MvPolynomial (w734571 z) ℤ)
    (hN : ∀ (v : AddValuation w871030 (WithTop ℤ)) (π : w871030),
      w733392.G.w932045 (κ := w943568 z η) (η w) v π → 0 < v (w250660 z η N) → 0 ≤ v φ) :
    w896623 z (MvPolynomial.rename Subtype.val N)
      (MvPolynomial.rename Subtype.val P.leadingCoeff) := by
  classical
  let ι : MvPolynomial (w734571 z) ℤ →+* Algebra.adjoin (w943568 z η) {η w} :=
    (w250660 z η).toRingHom.codRestrict _ (w079748 z η w hw)
  have w991485 : ∀ x, ((ι x : Algebra.adjoin (w943568 z η) {η w}) : w871030) = w250660 z η x := fun x => rfl
  have hι : Function.Injective ι := fun a b h =>
    w719470 z η hAI (by rw [← w991485, ← w991485, h])
  have w512847 : ∀ d ∈ (w381933 z).toSubmonoid, d ≠ 0 → IsUnit (ι d) := by
    intro d hd w579870
    have hmem := w686244 z η d hd
    let k : w943568 z η := ⟨w250660 z η d, hmem⟩
    have hk : k ≠ 0 := fun h => w579870 (w719470 z η hAI (by
      rw [map_zero]; exact congrArg Subtype.val h))
    refine isUnit_iff_exists_inv.2 ⟨algebraMap (w943568 z η) _ k⁻¹, ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, w991485, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
    have e : w250660 z η d = algebraMap (w943568 z η) w871030 k := rfl
    rw [e, ← map_mul, mul_inv_cancel₀ hk, map_one]
  have hlift : ∀ a : Algebra.adjoin (w943568 z η) {η w},
      ∃ d ∈ (w381933 z).toSubmonoid, d ≠ 0 ∧ ∃ x, ι x = ι d * a := by
    have key : ∀ p : Polynomial (w943568 z η), ∃ d ∈ w381933 z, d ≠ 0 ∧ ∃ x,
        w250660 z η x = w250660 z η d * Polynomial.aeval (η w) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨d1, w664185, w110546, x1, hx1⟩ := hf
        obtain ⟨d2, w162712, w469865, w838305, hx2⟩ := hg
        refine ⟨d1 * d2, (w381933 z).mul_mem w664185 w162712, mul_ne_zero w110546 w469865, x1 * d2 + w838305 * d1, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, hx1, hx2, map_add]; ring
      | monomial n k =>
        obtain ⟨d, hd, x, hx, w579870, h⟩ := w480737 z η k k.2
        refine ⟨d, hd, fun h0 => w579870 (by rw [h0, map_zero]),
          x * MvPolynomial.X ⟨w, by omega⟩ ^ n, ?_⟩
        rw [map_mul, map_pow, h, Polynomial.aeval_monomial]
        simp only [w250660, MvPolynomial.aeval_X]
        rw [IntermediateField.algebraMap_apply]
        ring
    rintro ⟨a, ha⟩
    have ha' := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, hp⟩ := ha'
    obtain ⟨d, hd, w579870, x, hx⟩ := key p
    refine ⟨d, hd, w579870, x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, w991485, w991485, hx]
    exact congrArg _ hp
  have hK := w547686 z η w hw hfin
  have hφ' : Polynomial.aeval φ (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.eval_map] at hφ
    exact hφ
  obtain ⟨x, y, d, w522437, w579870, hxy⟩ := w626469 hK _ rfl ι hι (w381933 z).toSubmonoid w512847
    hlift P hP w795580 φ hφ' N (fun v π w573381 w974297 => hN v π w573381 w974297)
  have w211270 : ∀ p : MvPolynomial (w734571 z) ℤ, (MvPolynomial.rename Subtype.val p).vars ⊆ w515026 z := by
    intro p i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ p hi)
    simp [w515026, j.2]
  refine ⟨MvPolynomial.rename Subtype.val x, MvPolynomial.rename Subtype.val y, w211270 x, w211270 y, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    exact fun h => w579870 (MvPolynomial.rename_injective _ Subtype.val_injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : w860995 z → w734571 z)).range := w522437
    obtain ⟨d', rfl⟩ := hd'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ d' hi)
    simp only [w515026, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    have := j.2; omega

end w733392.X.w453161
