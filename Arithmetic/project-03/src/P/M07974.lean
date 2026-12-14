module
public import P.M53790
import P.M99598

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w476551 {F : Type*} [Field F] {K L : Subfield F} (hKL : K ≤ L) (q : Polynomial K)
    {x : F} (hx : x ∈ L) : Polynomial.aeval x q ∈ L := by
  rw [Polynomial.aeval_eq_sum_range]
  refine L.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact L.mul_mem (hKL (q.coeff i).2) (L.pow_mem hx i)

private theorem w877638 {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    (D : Derivation ℚ F F) {K L : Subfield F} (hKL : K ≤ L) (hD : ∀ y ∈ K, D y ∈ L) {x : F} (hxL : x ∈ L)
    (hx : IsAlgebraic K x) : D x ∈ L := by
  classical
  have key : ∀ q : Polynomial K,
      D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have h : D (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * D x =
          (D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x) +
            (D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x) := by
        simp only [map_add]
        ring
      rw [h]
      exact L.add_mem hp hq
    | monomial n c =>
      have h : D (Polynomial.aeval x (Polynomial.monomial n c)) -
          Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n c)) * D x =
            x ^ n * D (algebraMap K F c) := by
        simp only [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
          Polynomial.derivative_monomial, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
        ring
      rw [h]
      exact L.mul_mem (L.pow_mem hxL n) (hD _ c.2)
  have hint : IsIntegral K x := hx.isIntegral
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hp : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hd := hsep.aeval_derivative_ne_zero hp
  have h1 := key (minpoly K x)
  rw [hp, map_zero, zero_sub] at h1
  have h2 := L.neg_mem h1
  rw [neg_neg] at h2
  have h3 := L.mul_mem (L.inv_mem (w476551 hKL (Polynomial.derivative (minpoly K x)) hxL)) h2
  rwa [inv_mul_cancel_left₀ hd] at h3

private def w805815 {F : Type*} [Field F] [Algebra ℚ F] (D : Derivation ℚ F F) (L : Subfield F) :
    Subfield F where
  carrier := {y | y ∈ L ∧ D y ∈ L}
  zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact L.zero_mem⟩
  one_mem' := ⟨L.one_mem, by rw [Derivation.map_one_eq_zero]; exact L.zero_mem⟩
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, by rw [map_add]; exact L.add_mem ha.2 hb.2⟩
  mul_mem' ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact L.add_mem (L.mul_mem ha.1 hb.2) (L.mul_mem hb.1 ha.2)⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, by rw [map_neg]; exact L.neg_mem ha.2⟩
  inv_mem' a ha := ⟨L.inv_mem ha.1, by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact L.mul_mem (L.neg_mem (L.pow_mem (L.inv_mem ha.1) 2)) ha.2⟩

private theorem w434801 (w592256 : w555918 g M) {f : Frame g M}
    (hf : w725268 M f ≠ 0) {y : w951984 g} (hy : y ∈ w407475 g M) :
    IsAlgebraic (Subfield.closure (Set.range fun i => w131093 (g := g) M (f i))) y := by
  classical
  set θ : w594081 g → w951984 g := fun i => w131093 M (f i) with hθ
  have w083319 : w056416.w999892.v882934 (fun s => w252331 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [w725268, w637918, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (w144373 g : Set (w594081 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => w947913 hx hy ha hb hab
  have hR : AlgebraicIndependent ℚ fun s => w252331 (g := g) M (f s) :=
    (w056416.w999892.w924973 hconv.isPreconnected w083319).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  have hF : AlgebraicIndependent ℚ θ :=
    hR.map' (f := IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g))
      (IsFractionRing.injective (w034115 g) (w951984 g))
  obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hy
  have w208364 : ¬ Transcendental (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g) r) := by
    rw [← hF.option_iff_transcendental]
    intro hind
    let w : Option (w594081 g) → w666587 g M := fun o =>
      o.elim ⟨r, hr⟩ fun s => ⟨w252331 M (f s), w343485 M _⟩
    have hw : AlgebraicIndependent ℚ w := by
      refine AlgebraicIndependent.of_comp
        ((IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g)).comp (w666587 g M).val) ?_
      convert hind using 1
      funext o
      cases o <;> rfl
    have h1 := hw.cardinalMk_le_trdeg.trans w592256
    rw [Cardinal.mk_fintype, Fintype.card_option] at h1
    norm_cast at h1
    omega
  obtain ⟨p, hp0, hpx⟩ : IsAlgebraic (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g) r) := not_not.1 w208364
  set K0 := Subfield.closure (Set.range θ)
  have hle : ∀ z ∈ Algebra.adjoin ℚ (Set.range θ), z ∈ K0 := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact Subfield.subset_closure hz
    | algebraMap q =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem K0 q
    | add _ _ _ _ h1 h2 => exact K0.add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact K0.mul_mem h1 h2
  let i : Algebra.adjoin ℚ (Set.range θ) →+* K0 :=
    (algebraMap (Algebra.adjoin ℚ (Set.range θ)) (w951984 g)).codRestrict K0 fun s => hle _ s.2
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨p.map i, (Polynomial.map_ne_zero_iff hi).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K0 (w951984 g)).comp i = algebraMap (Algebra.adjoin ℚ (Set.range θ)) (w951984 g) :=
    RingHom.ext fun _ => rfl
  rw [hcomp, ← Polynomial.aeval_def, hpx]

private theorem w382907 (o : Option (w935068 g M ⊕ Frame g M ⊕
    (Fin g → w935068 g M))) : w874278 g M o ∈ w407475 g M := by
  refine Subalgebra.mem_map.2 ⟨_, ?_, rfl⟩
  rcases o with _ | a | f | E
  · exact w536690 M
  · exact w343485 M a
  · exact w616626 M f
  · exact w740119 M E

theorem w025950 (w592256 : w555918 g M) {f : Frame g M} (hf : w725268 M f ≠ 0) :
    ∃ D : w594081 g → Derivation ℚ (w951984 g) (w951984 g),
      (∀ i j, D i (w131093 M (f j)) = if i = j then 1 else 0) ∧
      (∀ i, ∀ x ∈ w868461 g M, D i x ∈ w868461 g M) ∧
      ∀ t, ∀ x ∈ w868461 g M, w200425 t x = ∑ i, w200425 t (w131093 M (f i)) * D i x := by
  classical
  set θ : w594081 g → w951984 g := fun i => w131093 M (f i) with hθ
  have : CharZero (w951984 g) := charZero_of_injective_algebraMap (algebraMap ℚ (w951984 g)).injective
  obtain ⟨A, hA⟩ : ∃ A : Matrix (w594081 g) (w594081 g) (w951984 g),
      A = Matrix.of fun t i => w200425 t (θ i) := ⟨_, rfl⟩
  have w192621 : ∀ t i, A t i = w200425 t (θ i) := fun t i => by rw [hA, Matrix.of_apply]
  have w557112 : A.det = algebraMap (w034115 g) (w951984 g) (w725268 M f) := by
    rw [hA]
    exact w772568 fun s => w252331 M (f s)
  have hunit : IsUnit A.det := by
    rw [w557112]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective (w034115 g) (w951984 g))).2 hf).isUnit
  have w197592 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have w983910 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let D : w594081 g → Derivation ℚ (w951984 g) (w951984 g) := fun i =>
    ∑ t, A⁻¹ i t • w200425 t
  have hD : ∀ i x, D i x = ∑ t, A⁻¹ i t * w200425 t x := fun i x => by
    simp only [D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have w637352 : ∀ i j, D i (θ j) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun w197592 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hD, ← h]
    simp only [w192621]
  refine ⟨D, w637352, fun i => ?_, fun t x _ => ?_⟩
  · set L := w868461 g M
    have w257143 : ∀ j, θ j ∈ L := fun j => Subfield.subset_closure ⟨some (Sum.inl (f j)), rfl⟩
    have hK0 : Subfield.closure (Set.range θ) ≤ w805815 (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨w257143 j, ?_⟩
      rw [w637352]
      split_ifs
      exacts [L.one_mem, L.zero_mem]
    have hT : L ≤ w805815 (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨o, rfl⟩
      have hxL : w874278 g M o ∈ L := Subfield.subset_closure ⟨o, rfl⟩
      exact ⟨hxL, w877638 (D i) (fun y hy => (hK0 hy).1) (fun y hy => (hK0 hy).2) hxL
        (w434801 w592256 hf (w382907 o))⟩
    exact fun x hx => (hT hx).2
  · calc w200425 t x = ∑ s, (A * A⁻¹) t s * w200425 s x := by
          rw [w983910]
          simp [Matrix.one_apply]
      _ = ∑ i, w200425 t (θ i) * D i x := by
          simp only [Matrix.mul_apply, hD, Finset.mul_sum, Finset.sum_mul, mul_assoc, w192621]
          exact Finset.sum_comm

end w439130.w611278.w808686
