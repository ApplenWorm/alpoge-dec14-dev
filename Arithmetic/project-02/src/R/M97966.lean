import Mathlib
import R.M25534
import R.M86799
import R.M14291
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M97060
import R.M70167
import R.M26590
import R.M29553
import R.M01054
import R.M95754
import R.M27649

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

theorem w352192 {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (h : I ≤ Z ^ m) : (Z.support : Set X) ⊆ w185976 I m := by
  intro x hx
  rw [w242306]
  have h1 : w787969 I x ≤ w787969 (Z ^ m) x := w249284 h x
  rw [w519673] at h1
  refine h1.trans (Ideal.pow_right_mono ?_ m)
  exact (w049242 Z x).mp hx

private theorem w286712 {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  rw [w049242, w259104 I (x : X) ⟨U, hU⟩ x.2]
  constructor
  · intro hle y hy
    have h2 : (X.presheaf.germ U (x : X) x.2).hom y ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (x : X)) := hle (Ideal.mem_map_of_mem _ hy)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mp h2
  · intro hle
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mpr (hle hy)

private theorem w166476 {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) : ∃ x : U, hU.primeIdealOf x = q := by
  have hmem : hU.fromSpec.base q ∈ U := by
    have h1 : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rw [hU.range_fromSpec] at h1
    exact h1
  refine ⟨⟨hU.fromSpec.base q, hmem⟩, ?_⟩
  have hinj : Function.Injective hU.fromSpec.base := hU.fromSpec.isOpenEmbedding.injective
  apply hinj
  exact hU.fromSpec_primeIdealOf ⟨hU.fromSpec.base q, hmem⟩

private theorem w982758 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (g : Γ(X, U)) (x : U) (hxg : (x : X) ∈ X.basicOpen g) :
    g ∉ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  have hunit : IsUnit ((X.presheaf.germ U (x : X) x.2).hom g) :=
    (X.mem_basicOpen g (x : X) x.2).mp hxg
  intro hmem
  have h2 := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal g).mpr hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp h2 hunit

private theorem w721284 {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (Z J : X.IdealSheafData) (w062432 : (Z.ideal ⟨U, hU⟩).IsRadical)
    (hsupp : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ J.support) :
    J.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
  have w306385 : (Z.ideal ⟨U, hU⟩).radical = Z.ideal ⟨U, hU⟩ := w062432.radical
  rw [← w306385, Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro q ⟨w094685, w423175⟩
  obtain ⟨x, hxq⟩ := w166476 hU ⟨q, w423175⟩
  have w652569 : (hU.primeIdealOf x).asIdeal = q := congrArg PrimeSpectrum.asIdeal hxq
  have w859824 : (x : X) ∈ Z.support := by
    refine (w286712 Z hU x).mpr ?_
    rw [w652569]
    exact w094685
  have hxJ := hsupp (x : X) w859824 x.2
  have hfin := (w286712 J hU x).mp hxJ
  rw [w652569] at hfin
  exact hfin

private theorem w377274 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : X.affineOpens) (hW : ∀ y : X, y ∈ W.1 → y ∉ Z.support) : Z.ideal W = ⊤ := by
  by_contra w713276
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ w713276
  have : P.IsPrime := hP.isPrime
  obtain ⟨x, hxq⟩ := w166476 W.2 ⟨P, hP.isPrime⟩
  have w652569 : (W.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
  refine hW (x : X) x.2 ?_
  refine (w286712 Z W.2 x).mpr ?_
  rw [w652569]
  exact hle

private theorem w554716 {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (hloc : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 →
      ∃ g : Γ(X, V.1), x ∈ X.basicOpen g ∧
        I.ideal (X.affineBasicOpen g) ≤ Z.ideal (X.affineBasicOpen g) ^ m) :
    I ≤ Z ^ m := by
  have key : ∀ V : X.affineOpens, I.ideal V ≤ (Z ^ m).ideal V := by
    intro V
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    intro a ha
    by_contra hcon
    have hcol : ((Z.ideal V) ^ m).colon (Ideal.span {a}) ≠ ⊤ := by
      intro htop
      have h1 : (1 : Γ(X, V.1)) ∈ ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
        rw [htop]; exact Submodule.mem_top
      have h2 := Submodule.mem_colon.mp h1 a (Ideal.mem_span_singleton_self a)
      rw [smul_eq_mul, one_mul] at h2
      exact hcon h2
    obtain ⟨P, hP, w704251⟩ := Ideal.exists_le_maximal _ hcol
    have : P.IsPrime := hP.isPrime
    obtain ⟨x, hxq⟩ := w166476 V.2 ⟨P, hP.isPrime⟩
    have w652569 : (V.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
    obtain ⟨g, hxg, w053551⟩ := hloc V (x : X) x.2
    have w220496 : g ∉ P := by
      have hg := w982758 V.2 g x hxg
      rw [w652569] at hg
      exact hg
    let _ : Algebra Γ(X, V.1) Γ(X, X.basicOpen g) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
    have : IsLocalization.Away g Γ(X, X.basicOpen g) := V.2.isLocalization_basicOpen g
    have hI : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (I.ideal V) =
        I.ideal (X.affineBasicOpen g) := I.map_ideal_basicOpen V g
    have w512847 : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (Z.ideal V) =
        Z.ideal (X.affineBasicOpen g) := Z.map_ideal_basicOpen V g
    have hmem : (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) a ∈
        Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) ((Z.ideal V) ^ m) := by
      rw [Ideal.map_pow, w512847]
      exact w053551 (hI ▸ Ideal.mem_map_of_mem _ ha)
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)] at hmem
    obtain ⟨⟨w128421, w942729⟩, heq⟩ := hmem
    rw [← map_mul] at heq
    obtain ⟨tm, hct⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
      Γ(X, X.basicOpen g)).mp heq
    have w597214 : ((tm : Γ(X, V.1)) * (w942729 : Γ(X, V.1))) * a ∈ (Z.ideal V) ^ m := by
      have h3 : ((tm : Γ(X, V.1)) * (w942729 : Γ(X, V.1))) * a
          = (tm : Γ(X, V.1)) * (a * (w942729 : Γ(X, V.1))) := by ring
      rw [h3, hct]
      exact Ideal.mul_mem_left _ _ w128421.2
    have w120812 : ((tm : Γ(X, V.1)) * (w942729 : Γ(X, V.1))) ∈
        ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
      refine Submodule.mem_colon.mpr ?_
      intro q hq
      obtain ⟨cc, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      have h4 : ((tm : Γ(X, V.1)) * (w942729 : Γ(X, V.1))) • (cc * a)
          = cc * (((tm : Γ(X, V.1)) * (w942729 : Γ(X, V.1))) * a) := by
        rw [smul_eq_mul]; ring
      rw [h4]
      exact Ideal.mul_mem_left _ _ w597214
    obtain ⟨i, hi⟩ := tm.2
    obtain ⟨j, hj⟩ := w942729.2
    have w082701 : (tm : Γ(X, V.1)) * (w942729 : Γ(X, V.1)) = g ^ (i + j) := by
      rw [← hi, ← hj, pow_add]
    have w141082 : g ^ (i + j) ∈ P := w082701 ▸ w704251 w120812
    exact w220496 (hP.isPrime.mem_of_pow_mem _ w141082)
  exact key

private theorem w864122 (k : Type*) [Field k] [CharZero k]
    (R : Type*) [CommRing R] [Algebra k R] {r : ℕ} (hr : 1 ≤ r) : IsUnit ((r : ℕ) : R) := by
  have h0 : ((r : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((r : ℕ) : R) = algebraMap k R ((r : ℕ) : k) := (map_natCast (algebraMap k R) r).symm
  rw [h1]
  exact IsUnit.map (algebraMap k R) (IsUnit.mk0 ((r : ℕ) : k) h0)

theorem w536699 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : w624375 p U n) (Z : X.IdealSheafData) (S : Finset (Fin n))
    (h : w360251 Z U = c.w230504 S) :
    (Z.ideal ⟨U, hU⟩).IsRadical := by
  classical
  have w428092 : Ideal.map c.w501774 (w234372 k n S) = Z.ideal ⟨U, hU⟩ :=
    c.w684096 hU Z S h
  have hg := w003769 k n S c.w501774 (c.w042043 hU)
    (Z.ideal ⟨U, hU⟩) w428092.symm
  let _ : Algebra (w543347 k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
    RingHom.toAlgebra
      (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.w501774).comp (w299130 k n S).toRingHom)
  have : Algebra.Etale (w543347 k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := hg
  have w418967 : IsReduced (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := by
    refine isReduced_ofLocalizationMaximal _ ?_
    intro q hq
    have : q.IsPrime := hq.isPrime
    have := w358300 k (n - S.card)
      (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) q
    have : IsDomain (Localization.AtPrime q) := inferInstance
    exact ⟨fun x hx => hx.eq_zero⟩
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr w418967

theorem w684531 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : w624375 p U n) (Z : X.IdealSheafData)
    (S : Finset (Fin n)) (h : w360251 Z U = c.w230504 S) (m : ℕ)
    (I : X.IdealSheafData)
    (w472461 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ w185976 I m) :
    I.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  let w230157 : Algebra k Γ(X, U) := w574930 k p U
  let w468864 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have w125541 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.v648322
  have w393971 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.w808649 hU
  let xs : {i : Fin n // i ∈ S} → Γ(X, U) := fun i => c.v724479 i.1
  let w878712 : {i : Fin n // i ∈ S} → Derivation k Γ(X, U) Γ(X, U) :=
    fun i => w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1)
  have hD : ∀ i j : {i : Fin n // i ∈ S}, w878712 i (xs j) = if i = j then 1 else 0 := by
    intro i j
    show (w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1))
        (c.v724479 j.1) = if i = j then 1 else 0
    rw [← c.w603858 j.1, w165449.w400839]
    have hiff : (ULift.up.{u} i.1 = ULift.up.{u} j.1) ↔ i = j := by
      constructor
      · intro hh
        exact Subtype.ext (congrArg ULift.down hh)
      · intro hh
        rw [hh]
    by_cases hij : i = j
    · rw [if_pos (hiff.mpr hij), if_pos hij]
    · rw [if_neg (fun hh => hij (hiff.mp hh)), if_neg hij]
  have hrange : Set.range xs = c.v724479 '' (S : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have w477261 : Ideal.span (Set.range xs) = Z.ideal ⟨U, hU⟩ := by
    rw [hrange, c.w301477 hU Z S h]
  have hunit : ∀ r : ℕ, 1 ≤ r → IsUnit ((r : ℕ) : Γ(X, U)) := by
    intro r hr
    exact w864122 k Γ(X, U) hr
  have hbase : w307510 k (m - 1) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ := by
    have h1 : (w636749 k p (m - 1) I).ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
      refine w721284 hU Z (w636749 k p (m - 1) I)
        (w536699 p hU c Z S h) ?_
      intro y hy hyU
      have h2 : ((w636749 k p (m - 1) I).support : Set X) = w185976 I m :=
        w094262 k p I hm
      have h3 : y ∈ w185976 I m := w472461 y hy hyU
      rw [← h2] at h3
      exact h3
    calc w307510 k (m - 1) (I.ideal ⟨U, hU⟩)
        = (w636749 k p (m - 1) I).ideal ⟨U, hU⟩ :=
          (w573642 k p (m - 1) I ⟨U, hU⟩).symm
      _ ≤ Z.ideal ⟨U, hU⟩ := h1
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      w307510 k (m - j) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ ^ j := by
    intro j
    induction j with
    | zero => intro hj; exact absurd hj (by omega)
    | succ j ih =>
      intro _ hjm
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simpa using hbase
      · intro f hf
        have w632446 : f ∈ w307510 k (m - j) (I.ideal ⟨U, hU⟩) :=
          w830227 k (show m - (j + 1) ≤ m - j by omega) _ hf
        have w784762 : f ∈ Z.ideal ⟨U, hU⟩ ^ j := ih hj0 (by omega) w632446
        have w641150 : ∀ i : {i : Fin n // i ∈ S}, (w878712 i) f ∈ Z.ideal ⟨U, hU⟩ ^ j := by
          intro i
          refine ih hj0 (by omega) ?_
          have h4 : (w878712 i) f ∈ w516337 k (w307510 k (m - (j + 1)) (I.ideal ⟨U, hU⟩)) :=
            w441353 k _ (w878712 i) hf
          rw [← w280806] at h4
          exact w830227 k (show m - (j + 1) + 1 ≤ m - j by omega) _ h4
        have hf' : f ∈ Ideal.span (Set.range xs) ^ j := by rw [w477261]; exact w784762
        have w652073 : ∀ i : {i : Fin n // i ∈ S}, (w878712 i) f ∈ Ideal.span (Set.range xs) ^ j := by
          intro i
          rw [w477261]
          exact w641150 i
        have hres := w824035 k xs w878712 hD (hunit j hj0) hf' w652073
        rw [w477261] at hres
        exact hres
  have hfin := key m hm le_rfl
  rw [Nat.sub_self, w677239] at hfin
  exact hfin

theorem w814279 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (m : ℕ)
    (w003287 : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n) (S : Finset (Fin n)),
        w360251 Z U = c.w230504 S)
    (w472461 : (Z.support : Set X) ⊆ w185976 I m) :
    I ≤ Z ^ m := by
  refine w554716 Z I m ?_
  intro V x hx
  by_cases w859824 : x ∈ Z.support
  · obtain ⟨U, hxU, n, c, S, hS⟩ := w003287 x w859824
    obtain ⟨g, hgU, hxg⟩ := V.2.exists_basicOpen_le (⟨x, hxU⟩ : U) hx
    refine ⟨g, hxg, ?_⟩
    have w799750 : IsAffineOpen (X.basicOpen g) := V.2.basicOpen g
    have w356670 : w360251 Z (X.basicOpen g) = (c.v243971 hgU).w230504 S :=
      w575961 hgU c Z S hS
    exact w684531 p w799750 (c.v243971 hgU) Z S w356670 m I
      (fun y hy _ => w472461 hy)
  · have w709687 : IsOpen ((Z.support : Set X)ᶜ) := Z.support.2.isOpen_compl
    have w535796 : x ∈ (⟨(Z.support : Set X)ᶜ, w709687⟩ : X.Opens) := w859824
    obtain ⟨g, w533260, hxg⟩ :=
      V.2.exists_basicOpen_le (⟨x, w535796⟩ : (⟨(Z.support : Set X)ᶜ, w709687⟩ : X.Opens)) hx
    refine ⟨g, hxg, ?_⟩
    have htop : Z.ideal (X.affineBasicOpen g) = ⊤ := by
      refine w377274 Z (X.affineBasicOpen g) ?_
      intro y hy
      have hy' : y ∈ X.basicOpen g := hy
      exact w533260 hy'
    rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]
    exact le_top

theorem w545916 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : w537593 p Z E) (m : ℕ)
    (w472461 : (Z.support : Set X) ⊆ w185976 I m) :
    I ≤ Z ^ m := by
  refine w814279 p Z I m ?_ w472461
  unfold w537593 at hE
  intro x hx
  obtain ⟨U, hxU, n, c, _, S, _, _, _, w512847⟩ := hE x hx
  exact ⟨U, hxU, n, c, S, w512847⟩

theorem w447584 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : w537593 p Z E) (m : ℕ) :
    I ≤ Z ^ m ↔ (Z.support : Set X) ⊆ w185976 I m :=
  ⟨fun h => w352192 Z I m h,
   fun h => w545916 p Z I E hE m h⟩

end w947660
