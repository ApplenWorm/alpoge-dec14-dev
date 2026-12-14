module
public import P.M06747

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma w993875 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma w361509 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away w765699 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma w533688 {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ w765699 m)
    (hm : 0 < m) (w029106 : f ≠ 0) : Nonempty (Proj.basicOpen w765699 f) := by
  have := w361509 w029106
  have hU := Proj.isAffineOpen_basicOpen w765699 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away w765699 f)) := inferInstance
  exact ⟨⟨_, w993875 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway w765699 f hf hm).inv.hom q)⟩⟩

private lemma w379152 (i : Fin 2) : Nonempty (w702092 i) :=
  w533688 (w274989 i) one_pos (X_ne_zero i)

private noncomputable def w757807 [IsIntegral w256029] (i : Fin 2) :
    Away w765699 (X i) →+* w256029.functionField :=
  haveI := w379152 i
  (w256029.germToFunctionField (w702092 i)).hom.comp
    (Proj.awayToSection w765699 (X i)).hom

private noncomputable def w741714 (i j : Fin 2) : Away w765699 (X i) :=
  Away.mk w765699 (w274989 i) 1 (X j) (by simpa using w274989 j)

private lemma w759404 [IsIntegral w256029] [Nonempty (w702092 0)] :
    w097255 = w757807 0 (w741714 0 1) := rfl

private lemma w324411 : Nonempty (Proj.basicOpen w765699 (X 0 * X 1)) :=
  w533688 (SetLike.mul_mem_graded (w274989 0) (w274989 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma w678270 [IsIntegral w256029] (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ w765699 1) (hx : X 0 * X 1 = X i * g)
    (a : Away w765699 (X i)) :
    haveI := w324411
    w757807 i a = w256029.germToFunctionField (Proj.basicOpen w765699 (X 0 * X 1))
      (Proj.awayToSection w765699 (X 0 * X 1) (awayMap w765699 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection w765699 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [w757807, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma w050507 :
    awayMap w765699 (w274989 1) (x := X 0 * X 1) rfl (w741714 0 1) *
      awayMap w765699 (w274989 0) (x := X 0 * X 1) (mul_comm _ _)
        (w741714 1 0) = 1 := by
  apply val_injective
  rw [val_mul, w741714, w741714, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private instance w556521 (x : w256029) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma w665278 (i j : Fin 2) (x : w256029) (hx : x ∈ w702092 i) :
    Proj.stalkIso' w765699 x (w256029.presheaf.germ (w702092 i) x hx
      (Proj.awayToSection w765699 (X i) (w741714 i j))) =
      mapId w765699 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (w741714 i j) :=
  Proj.stalkIso'_germ w765699 _ x hx _

private lemma w627416 (i j : Fin 2) (x : w256029) (hx : x ∈ w702092 i)
    (h : IsUnit (w256029.presheaf.germ (w702092 i) x hx
      (Proj.awayToSection w765699 (X i) (w741714 i j)))) :
    X j ∉ x.asHomogeneousIdeal := by
  have h1 : IsUnit (mapId w765699 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (w741714 i j)) := by
    convert h.map (Proj.stalkIso' w765699 x) using 1
    exact (w665278 i j x hx).symm
  replace h1 :=
    (isUnit_iff_isUnit_val (𝒜 := w765699) (𝔭 := x.asHomogeneousIdeal.toIdeal) _).2 h1
  have h2 : (mapId w765699 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (w741714 i j)).val =
      IsLocalization.mk' (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (X j)
        (⟨X i ^ 1, by simpa using hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  rw [h2, IsLocalization.AtPrime.isUnit_mk'_iff] at h1
  exact h1

private lemma w699495 [IsIntegral w256029] :
    w757807 0 (w741714 0 1) * w757807 1 (w741714 1 0) = 1 := by
  have := w324411
  rw [w678270 0 (w274989 1) rfl,
    w678270 1 (w274989 0) (mul_comm _ _), ← map_mul, ← map_mul,
    w050507, map_one, map_one]

private lemma w779259 [IsIntegral w256029] [Nonempty (w702092 0)] :
    w097255⁻¹ = w757807 1 (w741714 1 0) := by
  rw [w759404]
  exact (eq_inv_of_mul_eq_one_right w699495).symm

theorem w484017 : w331009 := by
  intro _ _ x
  have hreg : ∀ (i j : Fin 2) (hx : x ∈ w702092 i),
      algebraMap (w256029.presheaf.stalk x) w256029.functionField
        (w256029.presheaf.germ (w702092 i) x hx
          (Proj.awayToSection w765699 (X i) (w741714 i j))) =
        w757807 i (w741714 i j) := by
    intro i j hx
    have := w379152 i
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := w256029) hx _
  have key : ∀ (i j : Fin 2) (hx : x ∈ w702092 i) (a : w256029.presheaf.stalk x),
      algebraMap (w256029.presheaf.stalk x) w256029.functionField a *
        w757807 i (w741714 i j) = 1 → X j ∉ x.asHomogeneousIdeal := by
    intro i j hx a ha
    apply w627416 i j x hx
    refine isUnit_iff_exists_inv.2 ⟨a, ?_⟩
    apply IsFractionRing.injective (w256029.presheaf.stalk x) w256029.functionField
    rw [map_mul, hreg, map_one, mul_comm, ha]
  rw [w779259, w759404]
  refine ⟨⟨fun hx => ⟨_, hreg 0 1 hx⟩, ?_⟩, ⟨fun hx => ⟨_, hreg 1 0 hx⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    by_contra hx0
    have hx1 := (w474828 x).resolve_left hx0
    exact hx0 (key 1 0 hx1 a (by rw [ha]; exact w699495))
  · rintro ⟨a, ha⟩
    by_contra hx1
    have hx0 := (w474828 x).resolve_right hx1
    exact hx1 (key 0 1 hx0 a (by rw [ha, mul_comm]; exact w699495))

end w439130.V.w052580
