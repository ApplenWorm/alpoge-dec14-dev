import Mathlib

noncomputable section
open MvPolynomial IsLocalRing
namespace w675311.W.w447439

theorem v485645 {σ K k : Type} [Field K] [Field k] (O : ValuationSubring K) (φ : O →+* k) (x : σ → k) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L) (O' : ValuationSubring L) (f : O →+* O') (y : σ → ResidueField O'),
      (∀ a : O, (f a : L) = algebraMap K L a) ∧ ∀ g : MvPolynomial σ O, eval₂ ((residue O').comp f) y g = 0 ↔ eval₂ φ x g = 0 := by
  let F := FractionRing (MvPolynomial σ K)
  let L := AlgebraicClosure F
  let i : MvPolynomial σ K →+* L := (algebraMap F L).comp (algebraMap _ F)
  let j : MvPolynomial σ O →+* L := i.comp (map O.subtype)
  have w828903 : Function.Injective j := ((algebraMap F L).injective.comp (IsFractionRing.injective _ F)).comp (map_injective _ Subtype.val_injective)
  let p := RingHom.ker (eval₂Hom φ x)
  have : p.IsPrime := RingHom.ker_isPrime _
  have u : ∀ s : p.primeCompl, IsUnit (j s) := fun s => IsUnit.mk0 _ fun q => s.2 (by rw [(map_eq_zero_iff j w828903).1 q]; exact p.zero_mem)
  obtain ⟨O', h, lo⟩ := exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime p) u)
  let r : Localization.AtPrime p →+* O' := RingHom.codRestrict _ O'.toSubring h
  have : IsLocalHom r := lo
  let j' := r.comp (algebraMap (MvPolynomial σ O) _)
  refine ⟨L, inferInstance, inferInstance, (i.comp C).toAlgebra, O', j'.comp C, fun s => residue O' (j' (X s)), fun a => ?_, fun g => ?_⟩
  · exact (IsLocalization.lift_eq u (C a)).trans (congrArg i (map_C ..))
  · have e : eval₂Hom ((residue O').comp (j'.comp C)) (fun s => residue O' (j' (X s))) = (residue O').comp j' := ringHom_ext (fun a => by simp) fun s => by simp
    rw [show eval₂ _ _ g = residue O' (r (algebraMap _ _ g)) from DFunLike.congr_fun e g, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff _ p]
    exact not_not

variable {σ A B : Type} [CommRing A] [CommRing B]
theorem w440814 (f : A →+* B) (m : ℕ) (g : MvPolynomial σ A) : homogeneousComponent m (map f g) = map f (homogeneousComponent m g) := by
  ext α
  rw [coeff_homogeneousComponent, coeff_map, coeff_map, coeff_homogeneousComponent]
  split_ifs
  exacts [rfl, (map_zero f).symm]

theorem w382262 (f : A →+* B) {J : Ideal (MvPolynomial σ A)} {D q : ℕ} {G : Fin q → MvPolynomial σ A}
    (hG : ∀ h ∈ J, homogeneousComponent D h ∈ Submodule.span A (Set.range G)) {g : MvPolynomial σ B} (hg : g ∈ J.map (map f)) (d : g.IsHomogeneous D) :
    ∃ c : Fin q → B, ∑ j, c j • map f (G j) = g := by
  let V := Submodule.span B (map f '' (J : Set (MvPolynomial σ A)))
  have w382937 : ∀ s, V ≤ V.comap (LinearMap.mulLeft B (X s)) := fun s => Submodule.span_le.2 (by
    rintro _ ⟨h, hh, rfl⟩
    exact Submodule.subset_span ⟨X s * h, J.mul_mem_left _ hh, by simp⟩)
  have w093127 : ∀ r : MvPolynomial σ B, ∀ v ∈ V, r * v ∈ V := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => exact fun v w573381 => smul_eq_C_mul v a ▸ V.smul_mem a w573381
    | add p q a b => exact fun v w573381 => add_mul p q v ▸ V.add_mem (a v w573381) (b v w573381)
    | mul_X p s a => exact fun v w573381 => mul_assoc p (X s) v ▸ a _ (w382937 s w573381)
  have w769639 : g ∈ V := by
    clear d
    induction hg using Submodule.span_induction with
    | mem _ h => exact Submodule.subset_span h
    | zero => exact V.zero_mem
    | add _ _ _ _ a b => exact V.add_mem a b
    | smul r v _ a => exact w093127 r v a
  have le : V ≤ (Submodule.span B (Set.range fun j => map f (G j))).comap (homogeneousComponent D) := Submodule.span_le.2 (by
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (hG h hh)
    refine (Submodule.mem_span_range_iff_exists_fun B).2 ⟨fun j => f (c j), ?_⟩
    rw [w440814, ← e, map_sum]
    simp [smul_eq_C_mul])
  have := (Submodule.mem_span_range_iff_exists_fun B).1 (le w769639)
  rwa [homogeneousComponent_of_mem (n := D) d, ite_eq_left rfl] at this

theorem w581994 {c q : ℕ} (a : Fin c → Fin q → A) (b : Fin q → Fin c → A) (h : (Matrix.of fun i j => ∑ l, a i l * b l j).det ≠ 0) :
    ∃ ι : Fin c → Fin q, (Matrix.of fun i j => b (ι i) j).det ≠ 0 := by
  by_contra n
  refine h ?_
  have e := (Matrix.detRowAlternating (n := Fin c) (R := A)).toMultilinearMap.map_sum fun i l => a i l • b l
  rw [show (fun i => ∑ l, a i l • b l) = fun i j => ∑ l, a i l * b l j from funext fun i => funext fun j => by simp] at e
  refine e.trans (Finset.sum_eq_zero fun ι _ => ?_)
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (not_not.1 fun q => n ⟨ι, q⟩)

theorem v493246 {k : Type} [CommRing k] {q : ℕ} (f : A →+* B) (ρ : B →+* k) (y : σ → k) (u : Fin q → B) (G : Fin q → MvPolynomial σ A) (s : σ) :
    eval₂ ρ y (pderiv s (∑ j, u j • map f (G j))) = ∑ l, ρ (u l) * eval₂ (ρ.comp f) y (pderiv s (G l)) := by
  rw [map_sum, eval₂_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Derivation.map_smul, smul_eq_C_mul, eval₂_mul, eval₂_C, pderiv_map, eval₂_map]
end w675311.W.w447439
