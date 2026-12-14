import P.M05916
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w341306

def w368789 {n : ℕ} {A : Type} (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => x (i, j)

def w636962 {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  subst (w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)

theorem w791158 {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) :
    (w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map (eval x) = w368789 x := by
  ext i j
  simp [w368789]

theorem w987687 {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) (F : MvPolynomial (Fin n) R) :
    map (eval x) (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = F := by
  rw [map_map]
  have h : (eval x).comp (C : R →+* MvPolynomial (Fin n × Fin n) R) = RingHom.id R := by
    ext a
    simp
  rw [h, map_id]

theorem w368358 (w582664 : w711768) {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R)
    (F : MvPolynomial (Fin n) R) : map (eval x) (w636962 F) = subst (w368789 x) F := by
  have h := ((w582664 n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.1 R (eval x)).1
    (w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  rw [w791158, w987687] at h
  exact h

theorem w444536 (w582664 : w711768) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (r : Fin n × Fin n) (α : v860484 n) :
    pderiv r ((w636962 F).coeff α) = (X r.2 * w636962 (pderiv r.1 F)).coeff α := by
  classical
  have h1 := ((w582664 n (MvPolynomial (Fin n × Fin n) R) (w636962 F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (w582664 n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : w106649 (pderiv r : Derivation R (MvPolynomial (Fin n × Fin n) R) (MvPolynomial (Fin n × Fin n) R))
      (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  have h5 : subst (w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
      (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) = 0 := by
    unfold subst
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold w636962
  rw [h4]
  congr 1
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 r.2) = 1 :=
      pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 j) = 0 :=
      pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) i j) = 0 :=
      pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem w561336 (w582664 : w711768) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → v860484 n) (x : Fin n × Fin n → R) :
    eval x ((w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).det * (trans I (w636962 F)).det) =
      (w368789 x).det * (trans I (subst (w368789 x) F)).det := by
  have h := ((w582664 n (MvPolynomial (Fin n × Fin n) R) (w636962 F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [w368358 w582664] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, w791158, h]

theorem w024020 (w582664 : w711768) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → v860484 n) (x : Fin n × Fin n → R) (hx : w368789 x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((w636962 F).coeff (I q))).det = (trans I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((w636962 F).coeff (I q))) = (X r.2 * pderiv r.1 F).coeff (I q)
  rw [w444536 w582664, ← coeff_map, map_mul, map_X, w368358 w582664, hx, (w582664 n R (pderiv r.1 F)).1]

theorem w296490 : w711768 → v834856 → Lift → w238359 := by
  intro w582664 tr li n d k L _ _ _ _ _ O F hd hO hF hG
  classical
  obtain ⟨F₀, rfl, hs⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  have hF₀ : F₀.IsHomogeneous d := IsHomogeneous.of_map O.subtype_injective hF
  haveI : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_ringHom ((IsLocalRing.residue O).comp f).injective
  have hb := (w582664 n O F₀).2.2.2.2.2.1 (IsLocalRing.ResidueField O) (IsLocalRing.residue O)
  obtain ⟨I, hI⟩ := tr n d (IsLocalRing.ResidueField O) (map (IsLocalRing.residue O) F₀) hd
    (hF₀.map _) (hb.2.2.2.2 hs)
  have hu : IsUnit (trans I F₀).det := by
    rw [hb.2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hI
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hI
  let x₀ : Fin n × Fin n → O := fun r => (1 : Matrix (Fin n) (Fin n) O) r.1 r.2
  have hx₀ : w368789 x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin n × Fin n) (fun q => (w636962 F₀).coeff (I q))
    ((w368789 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) O)).det * (trans I (w636962 F₀)).det) x₀ (by
      rw [map_mul, w561336 w582664, w024020 w582664 F₀ I x₀ hx₀, hx₀, (w582664 n O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [w561336 w582664] at hx2
  have h1 : IsUnit (w368789 x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (trans I (subst (w368789 x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin n) O := Matrix.GeneralLinearGroup.mk'' (w368789 x) h1
  let g : GL (Fin n) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (w368789 x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : subst g.val (map O.subtype F₀) = map O.subtype (subst (w368789 x) F₀) := by
    rw [hg]
    exact (((w582664 n O F₀).2.2.2.2.2.1 L O.subtype).1 (w368789 x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (w368789 x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← w368358 w582664, coeff_map, ← hc]
    rfl
  · rw [hsub, ((w582664 n O (subst (w368789 x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end w341306
