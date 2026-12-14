import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M81519
import P.M44476
import P.M11158
import P.M68368
import P.M85954

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w423566

open w733392 w733392.F w733392.G Polynomial WeierstrassCurve.Affine

theorem w659731 : w580438 := by
  intro w131897 w742685 _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, w972207 (m P) = φ (w972207 P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have w181343 : w571884 (φ l) (C.map m) = m '' w571884 l C := by
    have h0 : w571884 (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (w571884 l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : w131897 → w131897) (g' : w742685 → w742685), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ w571884 (φ l) (C.map m), g' (w972207 T) = φ (∑ᶠ T ∈ w571884 l C, g (w972207 T)) := by
    intro g g' hg
    rw [w181343, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (w972207 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have w472461 : v121985 (φ l) (C.map m) = v121985 l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have w918567 : ((v121985 (φ l) (C.map m) : ℕ) : w742685) = φ (v121985 l C : w131897) := by rw [w472461, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have w158765 : v150566 (φ l) = φ (v150566 l) := by simp [v150566]
  have hsx : w986635 (φ l) (C.map m) = φ (w986635 l C) := by
    unfold w986635; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have w038255 : v379739 (φ l) (C.map m) = φ (v379739 l C) := by
    unfold v379739
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have w342257 : v405800 (φ l) (C.map m) = φ (v405800 l C) := by
    unfold v405800
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨w472461, ?_, ?_, ?_⟩, hsx, w038255, w342257, by simp [g, w038255, w342257, w158765, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [w219778]
    · simp [w219778, a, map_ofNat]
    · simp [w219778, P, p, hsx, w918567, w158765, map_ofNat]
    · simp [w219778, Q, w038255, w918567, w158765, map_ofNat]
    · simp [w219778, R, w038255, w342257, w918567, w158765, map_ofNat]
  · unfold w962158
    rw [w181343, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (w972207 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.w868153
    rw [w181343, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / w972207 T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


open Polynomial in
theorem w910402 : w200760 := by
  intro K _ _ W
  have hsplit : ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have : Fact ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits := ⟨hsplit⟩
  have : (W.twoTorsionPolynomial.toPoly).IsSplittingField K (w646443 W) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    Normal.of_isSplittingField (W.twoTorsionPolynomial.toPoly)
  have : IsGalois K (W.twoTorsionPolynomial.toPoly).SplittingField := {}
  have h1 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal =
      Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    IsGalois.card_aut_eq_finrank K _
  have h2 : Module.finrank K (w646443 W) = Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    (IsSplittingField.algEquiv (w646443 W) (W.twoTorsionPolynomial.toPoly)).toLinearEquiv.finrank_eq
  have h3 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal ≤
      Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective (W.twoTorsionPolynomial.toPoly) (AlgebraicClosure K))
  have h4 : Nat.card ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    refine (Polynomial.ncard_rootSet_le _ _).trans ?_
    exact (Cubic.natDegree_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial])).le
  have h5 : Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  have w911673 : Module.finrank K (w646443 W) ≤ 6 := by omega
  have h7 : Module.finrank ℚ K * Module.finrank K (w646443 W) = Module.finrank ℚ (w646443 W) :=
    Module.finrank_mul_finrank ℚ K (w646443 W)
  rw [← h7]
  nlinarith



end w733392.F.w423566

namespace w733392.F

theorem w984203 : w580438 := w423566.w659731

theorem w054536 : w175882 := fun w131897 w742685 _ _ _ _ _ _ φ l m hm C _ =>
  (w984203 w131897 w742685 φ l m hm C).1

theorem w335404 : w200760 := w423566.w910402

end w733392.F
