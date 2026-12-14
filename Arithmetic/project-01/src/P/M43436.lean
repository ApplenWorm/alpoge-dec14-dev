module
public import P.M51566
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial
open scoped TensorProduct

namespace v897773

variable {ι : Type} [DecidableEq ι] (V : v897773 ι) (K : Type) [Field K]

private abbrev w877142 : Type := MvPolynomial {l : ι // l ∉ V.dependent} K

private abbrev w869164 : Type := MvPolynomial (V.dependent ⊕ Unit) (V.w877142 K)

private def v724479 (l : ι) : V.w869164 K :=
  if h : l ∈ V.dependent then X (Sum.inl ⟨l, h⟩) else C (X ⟨l, h⟩)

private def lift : MvPolynomial ι K →ₐ[K] V.w869164 K := aeval (V.v724479 K)

private def w735926 : V.dependent ⊕ Unit → V.w869164 K :=
  Sum.elim (fun i => V.lift K (map (Int.castRingHom K) (V.eqn i)))
    (fun _ => X (Sum.inr ()) * V.lift K (map (Int.castRingHom K) V.Δ) - 1)

private abbrev v687809 : Type := V.w869164 K ⧸ Ideal.span (Set.range (V.w735926 K))

private theorem w719948 (a : V.dependent) (l : ι) :
    pderiv (Sum.inl a) (V.v724479 K l) = V.lift K (pderiv (a : ι) (X l)) := by
  unfold v724479
  split_ifs with h
  · rw [pderiv_X, pderiv_X]
    by_cases w789970 : (a : ι) = l
    · have : a = ⟨l, h⟩ := Subtype.ext w789970
      subst this
      simp
    · have : a ≠ ⟨l, h⟩ := fun e => w789970 (by rw [e])
      simp [Ne.symm w789970, Ne.symm this]
  · have w789970 : (a : ι) ≠ l := fun e => h (e ▸ a.2)
    rw [pderiv_C, pderiv_X]
    simp [Ne.symm w789970]

private theorem w310073 (a : V.dependent) (g : MvPolynomial ι K) :
    pderiv (Sum.inl a) (V.lift K g) = V.lift K (pderiv (a : ι) g) := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show V.lift K (X l) = V.v724479 K l from aeval_X _ _, V.w719948 K a l]

private theorem w296978 (g : MvPolynomial ι K) :
    pderiv (Sum.inr ()) (V.lift K g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show V.lift K (X l) = V.v724479 K l from aeval_X _ _]
    unfold v724479
    split_ifs with h
    · simp [pderiv_X]
    · simp

private def w099686 : Algebra.PreSubmersivePresentation (V.w877142 K) (V.v687809 K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := V.w735926 K) id Function.injective_id

private theorem w130965 (i j : V.dependent ⊕ Unit) :
    (V.w099686 K).jacobiMatrix i j = pderiv i (V.w735926 K j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem w789326 : (V.w099686 K).jacobiMatrix.det =
    V.lift K (map (Int.castRingHom K)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det) *
      V.lift K (map (Int.castRingHom K) V.Δ) := by
  set M := (V.w099686 K).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, w130965, w735926, w296978]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ =
        ((V.lift K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))).mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, w130965, w735926, w310073, pderiv_map]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, w130965, w735926, w296978, pderiv_X]

private theorem v185279 : IsUnit (algebraMap (V.w869164 K) (V.v687809 K)
    (V.lift K (map (Int.castRingHom K) V.Δ))) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (V.w869164 K) (V.v687809 K) (X (Sum.inr ())), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (V.w869164 K) (V.v687809 K)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

private def w737080 : Algebra.SubmersivePresentation (V.w877142 K) (V.v687809 K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) where
  __ := V.w099686 K
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, V.w789326 K,
      map_mul]
    refine IsUnit.mul_iff.mpr ⟨isUnit_of_dvd_unit ?_ (V.v185279 K), V.v185279 K⟩
    exact map_dvd _ (map_dvd _ (map_dvd _ V.w245440))

private theorem w285359 : IsReduced (V.v687809 K) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (V.w877142 K) (V.v687809 K) :=
    (V.w737080 K).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  let L := FractionRing (V.w877142 K)
  have : IsReduced (L ⊗[V.w877142 K] V.v687809 K) :=
    Algebra.FormallyUnramified.isReduced_of_field L _
  let f := Algebra.TensorProduct.includeRight (R := V.w877142 K) (A := L) (B := V.v687809 K)
  have hf : Function.Injective f := by
    have : ⇑f = (LinearMap.rTensor (V.v687809 K) (Algebra.ofId (V.w877142 K) L).toLinearMap).comp
        (Algebra.TensorProduct.lid (V.w877142 K) (V.v687809 K)).symm.toLinearMap := by
      ext x; simp [f]
    rw [this]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (V.w877142 K) L)).comp
      (Algebra.TensorProduct.lid _ _).symm.injective
  exact isReduced_of_injective f hf

private theorem w649057 (f : MvPolynomial ι K)
    (hmem : V.lift K f ∈ Ideal.span (Set.range (V.w735926 K))) :
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i)) := by
  set δ := map (Int.castRingHom K) V.Δ
  set J := Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))
  let w898637 : V.w877142 K →+* Localization.Away δ :=
    eval₂Hom (algebraMap K (Localization.Away δ))
      (fun l => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (l : ι)))
  let χ : V.w869164 K →+* Localization.Away δ := eval₂Hom w898637
    (Sum.elim (fun a => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (a : ι)))
      (fun _ => IsLocalization.Away.invSelf δ))
  have hχ : ∀ g, χ (V.lift K g) = algebraMap (MvPolynomial ι K) (Localization.Away δ) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C k =>
      simp [χ, w898637, lift,
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (Localization.Away δ)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p l hp =>
      simp only [map_mul, hp]
      congr 1
      rw [show V.lift K (X l) = V.v724479 K l from aeval_X _ _]
      unfold v724479
      split_ifs with h <;> simp [χ, w898637]
  have hIJ : Ideal.span (Set.range (V.w735926 K)) ≤
      Ideal.comap χ (Ideal.map (algebraMap (MvPolynomial ι K) (Localization.Away δ)) J) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with i | u
    · simp only [w735926, Sum.elim_inl, SetLike.mem_coe, Ideal.mem_comap, hχ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp only [w735926, Sum.elim_inr, SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul,
        map_one, hχ]
      have : χ (X (Sum.inr ())) = IsLocalization.Away.invSelf δ := by simp [χ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
  have hf' := hIJ hmem
  rw [Ideal.mem_comap, hχ,
    IsLocalization.mem_map_algebraMap_iff (Submonoid.powers δ) (Localization.Away δ)] at hf'
  obtain ⟨⟨⟨a, ha⟩, ⟨m, k, rfl⟩⟩, h⟩ := hf'
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers δ) (Localization.Away δ)] at h
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := h
  refine ⟨j + k, ?_⟩
  have : δ ^ (j + k) * f = δ ^ j * a := by
    simp only at hc
    rw [← hc]; ring
  rw [this]
  exact J.mul_mem_left _ ha

end v897773

private theorem w884346 {A : Type} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (S : Type) (_ : Field S) (φ : A →+* S), ∀ a, φ a = 0 → a ∈ 𝔭 :=
  ⟨FractionRing (A ⧸ 𝔭), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭),
    fun a h => Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) (by simpa using h))⟩

open v897773 in
theorem w740300 : w298279 := by
  intro ι _ _ V K _ f hf
  have hrel : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range (V.w735926 K)))
      (V.w735926 K j) = 0 :=
    fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (V.w735926 K))) (V.lift K f) = 0 := by
    have := V.w285359 K
    refine IsNilpotent.eq_zero ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro 𝔭 w233979
    have : 𝔭.IsPrime := w233979
    obtain ⟨S, _, φ, hφ⟩ := w884346 𝔭
    let ψ : V.w869164 K →+* S := φ.comp (Ideal.Quotient.mk _)
    let : Algebra K S := (ψ.comp (algebraMap K (V.w869164 K))).toAlgebra
    have hψ : ∀ g : MvPolynomial ι K, aeval (fun l => ψ (V.v724479 K l)) g = ψ (V.lift K g) := by
      intro g
      rw [lift, aeval_def, aeval_def, eval₂_comp_left]
      rfl
    have hz : ∀ g : MvPolynomial ι ℤ, aeval (fun l => ψ (V.v724479 K l)) g =
        ψ (V.lift K (map (Int.castRingHom K) g)) := by
      intro g
      rw [← hψ, ← algebraMap_int_eq, aeval_map_algebraMap]
    have w972214 : ∀ j, ψ (V.w735926 K j) = 0 := fun j => by
      simp only [ψ, RingHom.comp_apply, hrel, map_zero]
    have heq : ∀ i, aeval (fun l => ψ (V.v724479 K l)) (V.eqn i) = 0 := fun i => by
      rw [hz]; exact w972214 (Sum.inl i)
    have hΔ : aeval (fun l => ψ (V.v724479 K l)) V.Δ ≠ 0 := by
      rw [hz]
      intro h
      have := w972214 (Sum.inr ())
      simp [w735926, h] at this
    have hfx := hf S _ heq hΔ
    rw [hψ] at hfx
    exact hφ _ hfx
  have hmem : V.lift K f ∈ Ideal.span (Set.range (V.w735926 K)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact V.w649057 K f hmem

end w439130.w611278
