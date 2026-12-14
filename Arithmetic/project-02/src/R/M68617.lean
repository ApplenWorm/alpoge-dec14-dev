import Mathlib
import R.M20593
import R.M29529
import R.M92275
import R.M25636

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

universe u v

def w230504 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ))

theorem w462432 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) :
    w230504 R S = Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) := rfl

theorem w521732 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) {i : σ}
    (hi : i ∈ S) : (MvPolynomial.X i : MvPolynomial σ R) ∈ w230504 R S :=
  Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

def w097826 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ) (hi : i ∈ S) :
    ↥(w230504 R S) :=
  ⟨MvPolynomial.X i, w521732 R S hi⟩

@[simp] theorem w106052 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ)
    (hi : i ∈ S) :
    ((w097826 R S i hi : ↥(w230504 R S)) : MvPolynomial σ R) = MvPolynomial.X i := rfl

private theorem w881991 {A : Type u} [CommRing A] (s : Set A)
    (P : Ideal ↥(reesAlgebra (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, w288251 (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : w288251 (Ideal.span s) a ∈ P := by
  obtain ⟨r, hr⟩ := a
  induction hr using Submodule.span_induction with
  | mem x hx => exact hP x hx _
  | zero =>
      have e : w288251 (Ideal.span s) (0 : ↥(Ideal.span s)) = 0 := by
        apply Subtype.ext
        simp [w113668]
      show w288251 (Ideal.span s) (0 : ↥(Ideal.span s)) ∈ P
      rw [e]
      exact P.zero_mem
  | add x y hx hy ihx ihy =>
      have e : w288251 (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩)
          = w288251 (Ideal.span s) ⟨x, hx⟩ + w288251 (Ideal.span s) ⟨y, hy⟩ := by
        apply Subtype.ext
        simp [w113668]
      show w288251 (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩) ∈ P
      rw [e]
      exact P.add_mem ihx ihy
  | smul c x hx ih =>
      have e : w288251 (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s)))
          = c • w288251 (Ideal.span s) ⟨x, hx⟩ := by
        apply Subtype.ext
        simp [w113668, Polynomial.smul_monomial, smul_eq_mul]
      show w288251 (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s))) ∈ P
      rw [e, Algebra.smul_def]
      exact Ideal.mul_mem_left P _ ih

private theorem w527478 {A : Type u} [CommRing A] (s : Set A)
    (P : HomogeneousIdeal (w329218 (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, w288251 (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : w288251 (Ideal.span s) a ∈ P :=
  w881991 s P.toIdeal (fun y hy hy2 => hP y hy hy2) a

theorem w830806 (R : Type u) [CommRing R] {σ : Type v}
    (S : Finset σ) :
    (⨆ i : ↥S, Scheme.Hom.opensRange
        (w091311 (w230504 R S) (w097826 R S i.1 i.2)))
      = (⊤ : (w446770 (w230504 R S)).Opens) := by
  refine le_antisymm le_top ?_
  rw [SetLike.le_def]
  intro x _
  have w229497 : x ∈ (⨆ a : ↥(w230504 R S),
      Proj.basicOpen (w329218 (w230504 R S)) (w288251 (w230504 R S) a)) := by
    rw [w231310]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp w229497
  by_contra hxn
  refine (Proj.mem_basicOpen ..).mp ha ?_
  refine w527478
    ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) _ ?_ a
  intro y hy hy2
  obtain ⟨i, hiS, rfl⟩ := hy
  by_contra hcon
  refine hxn (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, Finset.mem_coe.mp hiS⟩, ?_⟩)
  rw [w686611]
  exact (Proj.mem_basicOpen ..).mpr hcon

theorem w596157 (R : Type u) [CommRing R] {σ : Type v} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  have key : ∀ x : MvPolynomial σ R, x * MvPolynomial.X i = 0 → x = 0 := by
    intro x hx
    ext m
    have h := MvPolynomial.coeff_mul_X m i x
    rw [hx, MvPolynomial.coeff_zero] at h
    simp [← h]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

def w193775 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i =>
    if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
    else MvPolynomial.X i

theorem w090813 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ)
    (s : σ) (i : σ) :
    w193775 R S s (MvPolynomial.X i) =
      if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
      else MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

@[simp] theorem w705719 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (hi : i ∈ S) (w713276 : i ≠ s) :
    w193775 R S s (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s := by
  rw [w090813, if_pos ⟨hi, w713276⟩]

@[simp] theorem w752743 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) :
    w193775 R S s (MvPolynomial.X s) = (MvPolynomial.X s : MvPolynomial σ R) := by
  rw [w090813, if_neg]
  rintro ⟨-, h⟩
  exact h rfl

@[simp] theorem w774026 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (h : ¬ (i ∈ S ∧ i ≠ s)) :
    w193775 R S s (MvPolynomial.X i) = (MvPolynomial.X i : MvPolynomial σ R) := by
  rw [w090813, if_neg h]

theorem w618302 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (r : R) :
    w193775 R S s (MvPolynomial.C r) = (MvPolynomial.C r : MvPolynomial σ R) := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (w193775 R S s).commutes r

theorem w550567 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    Ideal.map (w193775 R S s).toRingHom (w230504 R S)
      = Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)} := by
  apply le_antisymm
  · rw [w462432, Ideal.map_span, Ideal.span_le]
    rintro y ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    show (w193775 R S s).toRingHom (MvPolynomial.X i) ∈
      Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)}
    by_cases h : i ∈ S ∧ i ≠ s
    · rw [show (w193775 R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s from
        w705719 R S s h.1 h.2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have w919002 : i = s := by
        by_contra w713276
        exact h ⟨Finset.mem_coe.mp hi, w713276⟩
      rw [show (w193775 R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) from w774026 R S s h, w919002]
      exact Ideal.mem_span_singleton_self _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : (MvPolynomial.X s : MvPolynomial σ R) ∈ w230504 R S := w521732 R S hs
    have h2 := Ideal.mem_map_of_mem ((w193775 R S s).toRingHom) h1
    rw [show (w193775 R S s).toRingHom (MvPolynomial.X s)
        = (MvPolynomial.X s : MvPolynomial σ R) from w752743 R S s] at h2
    exact h2

private theorem w670652 {A : Type u} [CommRing A] (I : Ideal A) (r : A) :
    ((w538680 I r : ↥(w329218 I 0)) : ↥(reesAlgebra I))
      = algebraMap A ↥(reesAlgebra I) r := by
  apply Subtype.ext
  rw [w346961]
  simp [Polynomial.C_eq_algebraMap]

private def w935904 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ↥(reesAlgebra (w230504 R S)) →+* MvPolynomial σ R :=
  w534387 (w230504 R S) (w193775 R S s).toRingHom (MvPolynomial.X s)
    (w550567 R S s hs) (w596157 R s)

private theorem w073533 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    w935904 R S s hs (algebraMap (MvPolynomial σ R) ↥(reesAlgebra (w230504 R S)) r)
      = w193775 R S s r :=
  w880058 (w230504 R S) (w193775 R S s).toRingHom (MvPolynomial.X s)
    (w550567 R S s hs) (w596157 R s) r

private theorem w289170 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    w935904 R S s hs (w288251 (w230504 R S) (w097826 R S s hs)) = 1 :=
  w019210 (w230504 R S) (w193775 R S s).toRingHom (MvPolynomial.X s)
    (w550567 R S s hs) (w596157 R s)
    (w097826 R S s hs) (by rw [w106052]; exact w752743 R S s)

private theorem w294476 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∀ y : ↥(Submonoid.powers (w288251 (w230504 R S) (w097826 R S s hs))),
      IsUnit (w935904 R S s hs (y : ↥(reesAlgebra (w230504 R S)))) := by
  rintro ⟨y, n, rfl⟩
  show IsUnit (w935904 R S s hs
    ((w288251 (w230504 R S) (w097826 R S s hs)) ^ n))
  rw [map_pow, w289170, one_pow]
  exact isUnit_one

private def w489178 {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I) :
    HomogeneousLocalization.Away (w329218 I) (w288251 I a) →+*
      Localization (Submonoid.powers (w288251 I a)) :=
  algebraMap (HomogeneousLocalization.Away (w329218 I) (w288251 I a))
    (Localization (Submonoid.powers (w288251 I a)))

private theorem w781896 {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I)
    (z : HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :
    w489178 I a z = HomogeneousLocalization.val z :=
  HomogeneousLocalization.algebraMap_apply ..

private def w700387 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    HomogeneousLocalization.Away (w329218 (w230504 R S))
        (w288251 (w230504 R S) (w097826 R S s hs)) →+* MvPolynomial σ R :=
  (IsLocalization.lift (w294476 R S s hs)).comp
    (w489178 (w230504 R S) (w097826 R S s hs))

private theorem w915699 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S)
    (z : HomogeneousLocalization.Away (w329218 (w230504 R S))
      (w288251 (w230504 R S) (w097826 R S s hs))) :
    w700387 R S s hs z =
      IsLocalization.lift (w294476 R S s hs) (HomogeneousLocalization.val z) := by
  show IsLocalization.lift (w294476 R S s hs)
      (w489178 (w230504 R S) (w097826 R S s hs) z) = _
  rw [w781896]

private theorem w109741 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    w700387 R S s hs (w501774 (w230504 R S) (w097826 R S s hs) r)
      = w193775 R S s r := by
  have w107972 : HomogeneousLocalization.val (w501774 (w230504 R S) (w097826 R S s hs) r)
      = Localization.mk
          ((w538680 (w230504 R S) r : ↥(reesAlgebra (w230504 R S)))) 1 := rfl
  rw [w915699, w107972, Localization.mk_eq_mk', IsLocalization.mk'_one,
    IsLocalization.lift_eq, w670652, w073533]

private def w861323 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    MvPolynomial σ R →+* HomogeneousLocalization.Away (w329218 (w230504 R S))
      (w288251 (w230504 R S) (w097826 R S s hs)) :=
  MvPolynomial.eval₂Hom
    ((w501774 (w230504 R S) (w097826 R S s hs)).comp
      (MvPolynomial.C : R →+* MvPolynomial σ R))
    (fun i => if h : i ∈ S ∧ i ≠ s then
        w224021 (w230504 R S) (w097826 R S s hs) (w097826 R S i h.1)
      else w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.X i))

private theorem w407208 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : R) :
    w861323 R S s hs (MvPolynomial.C r)
      = w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private theorem w301846 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (i : σ) :
    w861323 R S s hs (MvPolynomial.X i)
      = if h : i ∈ S ∧ i ≠ s then
          w224021 (w230504 R S) (w097826 R S s hs) (w097826 R S i h.1)
        else w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

private theorem w606349 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    w861323 R S s hs (MvPolynomial.X s)
      = w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.X s) := by
  rw [w301846, dif_neg]
  rintro ⟨-, h⟩
  exact h rfl

private theorem w745905 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    w861323 R S s hs (w193775 R S s f)
      = w501774 (w230504 R S) (w097826 R S s hs) f := by
  have key : (w861323 R S s hs).comp ((w193775 R S s).toRingHom)
      = w501774 (w230504 R S) (w097826 R S s hs) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show w861323 R S s hs (w193775 R S s (MvPolynomial.C r)) = _
      rw [w618302, w407208]
    · intro i
      show w861323 R S s hs (w193775 R S s (MvPolynomial.X i)) = _
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [w705719 R S s h.1 h.2, map_mul, w301846, dif_pos h, w606349]
        have hb := w542226 (w230504 R S) (w097826 R S s hs)
          (w097826 R S i h.1)
        rw [w106052, w106052] at hb
        exact hb.symm
      · rw [w774026 R S s h, w301846, dif_neg h]
  exact DFunLike.congr_fun key f

private theorem w871351 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    w700387 R S s hs (w861323 R S s hs f) = f := by
  have key : (w700387 R S s hs).comp (w861323 R S s hs) = RingHom.id (MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show w700387 R S s hs (w861323 R S s hs (MvPolynomial.C r)) = MvPolynomial.C r
      rw [w407208, w109741, w618302]
    · intro i
      show w700387 R S s hs (w861323 R S s hs (MvPolynomial.X i)) = MvPolynomial.X i
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [w301846, dif_pos h]
        have hb := w542226 (w230504 R S) (w097826 R S s hs)
          (w097826 R S i h.1)
        rw [w106052, w106052] at hb
        have h2 := congrArg (w700387 R S s hs) hb
        rw [w109741, map_mul, w109741,
          w705719 R S s h.1 h.2, w752743] at h2
        have hnzd := w596157 R s
        exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h2.symm
      · rw [w301846, dif_neg h, w109741, w774026 R S s h]
  exact DFunLike.congr_fun key f

private theorem w274508 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) : Function.Surjective (w861323 R S s hs) := by
  intro z
  obtain ⟨n, r, hr⟩ := w413743 (w230504 R S) (w097826 R S s hs) z
  have hLc : w700387 R S s hs
      (w501774 (w230504 R S) (w097826 R S s hs)
        ((w097826 R S s hs : ↥(w230504 R S)) : MvPolynomial σ R))
      = (MvPolynomial.X s : MvPolynomial σ R) := by
    rw [w109741, w106052, w752743]
  have hpL : w700387 R S s hs
      (w501774 (w230504 R S) (w097826 R S s hs)
        ((w097826 R S s hs : ↥(w230504 R S)) : MvPolynomial σ R) ^ n)
      = w700387 R S s hs
        (w501774 (w230504 R S) (w097826 R S s hs)
          ((w097826 R S s hs : ↥(w230504 R S)) : MvPolynomial σ R)) ^ n :=
    map_pow (w700387 R S s hs)
      (w501774 (w230504 R S) (w097826 R S s hs)
        ((w097826 R S s hs : ↥(w230504 R S)) : MvPolynomial σ R)) n
  have h2 : w700387 R S s hs z * (MvPolynomial.X s : MvPolynomial σ R) ^ n
      = w193775 R S s r := by
    have hcg := congrArg (w700387 R S s hs) hr
    rw [map_mul, hpL, hLc, w109741] at hcg
    exact hcg
  have w675870 : w861323 R S s hs ((MvPolynomial.X s : MvPolynomial σ R) ^ n)
      = w861323 R S s hs (MvPolynomial.X s) ^ n :=
    map_pow (w861323 R S s hs) (MvPolynomial.X s) n
  have h3 : w861323 R S s hs (w700387 R S s hs z) *
      w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.X s) ^ n
      = w501774 (w230504 R S) (w097826 R S s hs) r := by
    have hcg := congrArg (w861323 R S s hs) h2
    rw [map_mul, w675870, w606349, w745905] at hcg
    exact hcg
  have w851234 : w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.X s) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (w329218 (w230504 R S))
        (w288251 (w230504 R S) (w097826 R S s hs))) :=
    w556572 (w230504 R S) (w097826 R S s hs)
  have hnzd : w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.X s) ^ n ∈
      nonZeroDivisors (HomogeneousLocalization.Away (w329218 (w230504 R S))
        (w288251 (w230504 R S) (w097826 R S s hs))) :=
    pow_mem w851234 n
  refine ⟨w700387 R S s hs z, ?_⟩
  have h : w861323 R S s hs (w700387 R S s hs z) *
      w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.X s) ^ n
      = z * w501774 (w230504 R S) (w097826 R S s hs) (MvPolynomial.X s) ^ n := by
    rw [h3]
    exact hr.symm
  exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h

private theorem w468440 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∃ e : HomogeneousLocalization.Away (w329218 (w230504 R S))
        (w288251 (w230504 R S) (w097826 R S s hs)) ≃+* MvPolynomial σ R,
      e.symm.toRingHom.comp (w193775 R S s).toRingHom
        = w501774 (w230504 R S) (w097826 R S s hs) := by
  have hL : Function.LeftInverse (w700387 R S s hs) (w861323 R S s hs) :=
    fun f => w871351 R S s hs f
  refine ⟨(RingEquiv.ofBijective (w861323 R S s hs)
      ⟨hL.injective, w274508 R S s hs⟩).symm, ?_⟩
  rw [RingEquiv.symm_symm]
  refine RingHom.ext fun f => ?_
  exact w745905 R S s hs f

def w528147 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ)
    (hs : s ∈ S) :
    HomogeneousLocalization.Away (w329218 (w230504 R S))
        (w288251 (w230504 R S) (w097826 R S s hs)) ≃+* MvPolynomial σ R :=
  (w468440 R S s hs).choose

theorem w477919 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    (w528147 R S s hs).symm.toRingHom.comp (w193775 R S s).toRingHom
      = w501774 (w230504 R S) (w097826 R S s hs) :=
  (w468440 R S s hs).choose_spec

theorem w673453 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    w528147 R S s hs (w501774 (w230504 R S) (w097826 R S s hs) f)
      = w193775 R S s f := by
  have h := congrArg (fun g : MvPolynomial σ R →+*
      HomogeneousLocalization.Away (w329218 (w230504 R S))
        (w288251 (w230504 R S) (w097826 R S s hs)) => g f)
    (w477919 R S s hs)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe] at h
  rw [← h]
  exact (w528147 R S s hs).apply_symm_apply _

end w947660
