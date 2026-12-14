module
public import P.M21121
public import P.M10950

@[expose] public section

namespace w439130.w611278.v160468.v668685

open MvPolynomial TrivSqZeroExt

variable (k : Type) [Field k] [CharP k 2]

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev w355885 : w192698 k where
  Base := MvPolynomial Unit ℤ
  Red := MvPolynomial Unit k
  w289150 := Unit
  Func := Unit
  w042895 := Bool
  Frame := Unit
  Coord := Unit
  dim := 1
  order := 0
  w987364 := 1
  rank := 1
  red := map (Int.castRingHom k)
  grade := homogeneousSubmodule Unit k
  frame _ := X
  jacobian _ := 1
  w552726 := 0
  w382180 _ := by rw [map_one]; exact isHomogeneous_one Unit k
  w044060 := 0
  w341637 := 0
  w463037 := 0

noncomputable def w757627 : w114334 ℤ (X : Unit → MvPolynomial Unit ℤ) 1 where
  part := pderiv
  w384447 _ _ := by simp
  expand b := by
    induction b using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp_all [add_smul]
    | mul_X a i ha => simp_all [add_smul, smul_smul, mul_comm]

theorem w903289 {B R : Type} [CommRing B] [CommRing R] [CharP R 2] (π : B →+* R) :
    (w823243 π).w003172 1 := fun z γ => by
  have h : ∀ l j, (w823243 π).form l ((w335355 π).v690442 (z j)) =
      cond l 1 0 * (z j : DualNumber R).snd := fun l j => by
    cases l
    exacts [(zero_mul _).symm, (one_mul _).symm]
  refine (Matrix.det_fin_two _).trans ?_
  simp only [Matrix.of_apply, h]
  ring

noncomputable abbrev v452872 : v827334 (w355885 k) (MvPolynomial Unit k) where
  w270233 := MvPolynomial Unit ℤ
  Lift := Polynomial (MvPolynomial Unit ℤ)
  Total := DualNumber (MvPolynomial Unit k)
  w335355 := w335355 (map (Int.castRingHom k))
  coord := AlgHom.id _ _
  w698718 _ := rfl
  smooth := by
    convert Algebra.instFormallySmoothMvPolynomial (R := ℤ) Unit
    exact Subsingleton.elim _ _
  w778950 := inferInstance
  w802952 _ := w757627
  w823243 := w823243 _
  w903289 := w903289 _

noncomputable def w838073 {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (w335355 π).w556910 (w335355 π') where
  w830426 := φ
  onFun := v966233 φ
  matrix := 1
  w333324 r := by ext <;> simp [algebraMap_eq_inl, v966233]
  w934828 _ _ _ := trivial
  w560113 _ := map_one _
  w162249 b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [w335355, w858196, v966233]

theorem v252369 {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (w823243 π).v414766 (w823243 π') (w838073 π π' φ) 1 1 :=
  ⟨fun _ => by ext <;> simp [w823243, w838073, v966233], fun l ω => by
    cases l <;> simp [w823243, w838073, v966233, w194980.w556910.push]⟩

noncomputable def v563462 {A : Type} [CommRing A] (V : Type) [CommRing V] (ξ : A →+* V) (τ x : V) :
    MvPolynomial Unit A →+* V := eval₂Hom ξ fun _ => τ * x

theorem w900532 {A V : Type} [CommRing A] [CommRing V] (ξ : MvPolynomial Unit A →+* V)
    (τ : V) {d : ℕ} {a : MvPolynomial Unit A} (ha : a.IsHomogeneous d) :
    v563462 V (ξ.comp C) τ (ξ (X ())) a = τ ^ d * ξ a := by
  induction ha using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial e r he =>
    obtain rfl : e () = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using he
    simp [v563462, monomial_eq, Finsupp.prod_fintype, mul_pow, mul_left_comm]

def w410549 (d : ℤ) : Set (Polynomial (MvPolynomial Unit ℤ)) :=
  {w | ∃ (m j : ℕ) (b : MvPolynomial Unit ℤ),
    d = m ∧ b.IsHomogeneous m ∧ w = Polynomial.monomial j b}

theorem w351949 (v : Polynomial (MvPolynomial Unit ℤ)) :
    v ∈ AddSubgroup.closure (⋃ d, w410549 d) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial j b =>
    rw [← sum_homogeneousComponent b, map_sum]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, j, _, rfl, homogeneousComponent_isHomogeneous m b, rfl⟩)

noncomputable def w774826 : (v452872 k).w335355.v700250 where
  w187836 d := {b : MvPolynomial Unit ℤ | ∃ m : ℕ, d = m ∧ b.IsHomogeneous m}
  degree := w410549
  algebraMap_mem _ b := fun ⟨m, hm, hb⟩ => ⟨m, 0, b, hm, hb, rfl⟩
  w606037 := top_unique fun (b : MvPolynomial Unit ℤ) _ => by
    rw [← sum_homogeneousComponent b]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, rfl, homogeneousComponent_isHomogeneous m b⟩)
  w526588 := top_unique fun v _ => w351949 v
  w821762 _ v _ :=
    AddSubgroup.closure_mono (Set.subset_inter le_rfl fun _ _ => trivial) (w351949 v)
  twist V _ ξ τ := by
    let w545084 : Polynomial (MvPolynomial Unit ℤ) →+* V := ξ
    refine ⟨Polynomial.eval₂RingHom (v563462 V ((w545084.comp Polynomial.C).comp C) τ
      (w545084.comp Polynomial.C (X ()))) (w545084 Polynomial.X), ?_⟩
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change Polynomial.eval₂ _ _ _ = _ * w545084 _
    rw [Polynomial.eval₂_monomial, w900532 _ _ hb, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mul_assoc]

noncomputable def w067354 (t : kˣ) : MvPolynomial Unit k →ₐ[k] MvPolynomial Unit k :=
  aeval fun _ => C (t : k) * X ()

omit [CharP k 2] in
theorem w747075 (t : kˣ) {d : ℕ} {a : MvPolynomial Unit k} (ha : a.IsHomogeneous d) :
    w067354 k t a = C ((t : k) ^ d) * a := by
  rw [map_pow]
  exact w900532 (RingHom.id (MvPolynomial Unit k)) (C (t : k)) ha

noncomputable def w611206 (t : kˣ) : (v452872 k).w924271 (w774826 k) t where
  tow556910 := w838073 (map (Int.castRingHom k)) (map (Int.castRingHom k))
    (w067354 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  w621966 := w067354 k t
  w375310 _ _ ha := by rw [w747075 k t ha, smul_eq_C_mul]
  w640002 _ := rfl
  w825704 := by
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change v966233 _ (Polynomial.eval₂ _ _ _) = C _ • Polynomial.eval₂ _ _ _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    have h : v966233 (w067354 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
        DualNumber.eps = DualNumber.eps := by ext1 <;> simp [v966233]
    rw [h, ← smul_mul_assoc]
    congr 1
    ext1 <;> simp [v966233, algebraMap_eq_inl, w747075 k t (hb.map _)]
  compatible := by
    simpa only [zpow_zero, map_one] using v252369 (map (Int.castRingHom k))
      (map (Int.castRingHom k)) (w067354 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  w524762 := by
    rw [zpow_zero, map_one]
    exact Matrix.det_one

noncomputable abbrev v130188 : v420879 (w355885 k) where
  Gen := MvPolynomial Unit k
  Index := Unit
  Loc _ := MvPolynomial Unit k
  gen := v452872 k
  loc _ := v452872 k
  res _ :=
    { tow556910 := w838073 (map (Int.castRingHom k)) (map (Int.castRingHom k)) (RingHom.id _)
      onBase := RingHom.id _
      w582446 := RingHom.id _
      w938420 _ := rfl
      w891717 _ := by ext1 <;> simp [w838073, v966233]
      w321831 _ _ _ := trivial
      w177226 _ := rfl
      w640002 _ := rfl
      w968637 := Function.injective_id
      compatible := v252369 _ _ _
      w524762 := Matrix.det_one }
  w927926 := Function.injective_id
  w638511 z _ := ⟨z, rfl⟩
  w920673 _ := by rw [map_one, map_one]; exact isUnit_one
  split _ := w078388 _
  w290419 := w774826 k
  w028762 _ i := ⟨1, rfl, isHomogeneous_X ℤ i⟩
  w049599 := w611206 k

theorem w549108 {A : Type} [Field A] (x : MvPolynomial Unit k →+* A) :
    (v130188 k).v703907 x := by
  refine ⟨(), x, fun _ => rfl, ⟨x.comp ((fstHom k _ _).toRingHom.comp
    (Subalgebra.val ⊤).toRingHom), fun _ => rfl⟩, fun _ => (), ?_⟩
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h₁ : x 1 = 0 := congrFun h true
  simp at h₁

theorem w220622 {A : Type} [CommRing A] (x : MvPolynomial Unit k →+* A) :
    (v130188 k).v665085 x :=
  ⟨Set.univ, Ideal.span_univ, fun _ _ => ⟨(), (algebraMap A _).comp x, fun _ => rfl⟩⟩

end w439130.w611278.v160468.v668685
