import Mathlib
import R.M43716
import R.M66304
import R.M53536
import R.M28711
import R.M40120
import R.M58397
import R.M68617
import R.M69369
import R.M78761
import R.M82921
import R.M86799
import R.M86160
import R.M88175
import R.M73645
import R.M97060
import R.M61815
import R.M25595
import R.M70167
import R.M26590
import R.M25312
import R.M74765
import R.M29073
import R.M17658
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

private theorem w997759 {Y : Scheme.{u}} (U : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal U = ⊤ := by
  simp [Scheme.IdealSheafData.ideal_top]

private theorem w144697 {Y : Scheme.{u}} (A : Y.IdealSheafData)
    (U : Y.affineOpens) : ∀ j : ℕ, (A ^ j).ideal U = A.ideal U ^ j :=
  fun j => congrFun (Scheme.IdealSheafData.ideal_pow A j) U

private theorem w112778 {Y : Scheme.{u}} (U : Y.Opens) :
    w360251 (⊤ : Y.IdealSheafData) U = ⊤ := by
  simp [w830706]

private theorem w833216 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : w360251 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have h2 : w360251 D V = w360251 (⊤ : Y.IdealSheafData) V := by
    rw [w112778]
    exact h
  rw [w784628 D ⊤ ⟨V, hV⟩ h2, w997759]

theorem w551818
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (w937731 : w537593 p Z (H :: E)) (w523757 : H ≤ Z) (hπ : w718279 π Z)
    [QuasiCompact (w547425 π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      w642662 π Z ^ (m - l) * L l = (w636749 k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (w636749 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            w376506 k (π ≫ p) (w138317 π Z H) (n - l) (L l)).ideal V := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
  show ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (w636749 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            w376506 k (π ≫ p) (w138317 π Z H) (n - l) (L l)).ideal V
  obtain ⟨U, hxU, mm, c, S, aH, a, hZU, w876690, w275381, -, -, -, -⟩ :=
    w937731.w400040 hx₁
  obtain ⟨U', w338710, w181987, w832642, w658532, -⟩ := w575558 p (π.base x₁) U hxU
  obtain ⟨w441057, w993688, w255900⟩ : ∃ w441057 : w624375 p U' mm, w360251 Z U' = w441057.w230504 S ∧
      (w360251 H U' = ⊤ ∨ ∃ t : Fin mm, w360251 H U' = w441057.w230504 {t}) := by
    refine ⟨c.v243971 w832642, w575961 w832642 c Z S hZU, ?_⟩
    cases w934672 : aH with
    | none => exact Or.inl (w947660.w723250 H w832642 (w876690 w934672))
    | some t =>
        exact Or.inr ⟨t, w575961 w832642 c H {t} (w275381 t w934672)⟩
  have w324929 : x₁ ∈ π ⁻¹ᵁ U' := w181987
  obtain ⟨s, hs, w596719⟩ := w286857 π w441057 S hπ w993688 x₁ w324929
  obtain ⟨B, w908729, w493077⟩ : ∃ B : w248731 π w441057 S s, IsAffineOpen B.domain ∧ x₁ ∈ B.domain := by
    obtain ⟨V, w525143, w440107, hxV⟩ :=
      (w966279 π w441057 S hπ w993688 s hs).w128985 x₁ w596719
    refine ⟨(w966279 π w441057 S hπ w993688 s hs).v092244 V w525143, ?_, ?_⟩
    · rw [w248731.w896809]
      exact w440107
    · rw [w248731.w896809]
      exact hxV
  have w869464 : (w138317 π Z H).ideal ⟨B.domain, w908729⟩ = ⊤ ∨
      ∃ t : Fin mm, (w138317 π Z H).ideal ⟨B.domain, w908729⟩
          = Ideal.span {B.w667821.v724479 t} ∧ t ≠ s ∧ t ∈ S := by
    rcases w255900 with w011511 | ⟨t, w757326⟩
    · exact Or.inl (w833216 _ w908729
        (B.w931185 Z H w011511))
    · by_cases w082701 : t = s
      · subst w082701
        exact Or.inl (w833216 _ w908729
          (B.w411354 Z H hs w993688 w757326))
      · have htS : t ∈ S :=
          w269601 w658532 w441057 Z H S t w523757 w757326 w993688
            (π.base x₁) w181987 hx₁
        refine Or.inr ⟨t, ?_, w082701, htS⟩
        rw [B.w667821.w301477 w908729 _ {t}
          (B.w188167 Z H hs w993688 t htS w082701 w757326)]
        simp
  rcases w869464 with hP | ⟨t, hP, w082701, htS⟩
  · refine ⟨⟨B.domain, w908729⟩, w493077, ?_⟩
    refine le_trans ?_ (Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      w376506 k (π ≫ p) (w138317 π Z H) (n - l) (L l)) 0
      (Nat.zero_le n)) _)
    rw [w573642, w494254, hP,
      w852391, Nat.sub_zero]
  · refine ⟨⟨B.domain, w908729⟩, w493077, ?_⟩
    let w048734 : Algebra k Γ(X, U') := w574930 k p U'
    let w709464 : Algebra k Γ(X₁, B.domain) := w574930 k (π ≫ p) B.domain
    let w465054 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') := w441057.algebra
    let w854098 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.w667821.algebra
    have w340410 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      w441057.v648322
    have w830134 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.w667821.v648322
    have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      w441057.w808649 w658532
    have w100687 :
        Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.w667821.w808649 w908729
    let w504636 : DecidableEq (ULift.{u, 0} (Fin mm)) := Classical.decEq _
    have w899777 : ∀ j : Fin mm,
        w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X, U') ⟨j⟩ = w441057.v724479 j :=
      fun j => w441057.w603858 j
    have w992562 : ∀ j : Fin mm,
        w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨j⟩ = B.w667821.v724479 j :=
      fun j => B.w667821.w603858 j
    have w896707 : B.domain ≤ π ⁻¹ᵁ U' := B.w806573
    let φ : Γ(X, U') →ₐ[k] Γ(X₁, B.domain) :=
      { ((π.appLE U' B.domain w896707).hom) with
        commutes' := fun x => w115742 k p π U' B.domain w896707 x }
    obtain ⟨T, w920028⟩ : ∃ T : Finset (ULift.{u, 0} (Fin mm)),
        ∀ i : ULift.{u, 0} (Fin mm), i ∈ T ↔ i.down ∈ S := by
      refine ⟨S.map ⟨ULift.up, fun x y hxy => by simpa using hxy⟩, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hi
        rw [← hji]
        exact hj
      · intro hi
        exact Finset.mem_map.2 ⟨i.down, hi, rfl⟩
    have w941848 : (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (w920028 ⟨s⟩).2 hs
    have w646872 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (w920028 ⟨t⟩).2 htS
    have w136683 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ≠ ⟨s⟩ := fun hh => w082701 (congrArg ULift.down hh)
    have w660186 : ∀ i ∈ T, i ≠ (⟨s⟩ : ULift.{u, 0} (Fin mm)) →
        φ (w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i *
            w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rintro ⟨i⟩ w941877 w001702
      rw [w899777, w992562, w992562]
      exact B.w198486 i ((w920028 ⟨i⟩).1 w941877) (fun hh => w001702 (congrArg ULift.up hh))
    have w890153 : φ (w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X, U')
          (⟨s⟩ : ULift.{u, 0} (Fin mm))) =
        w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rw [w899777, w992562]
      exact B.w724764
    have hout : ∀ i ∉ T,
        φ (w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i := by
      rintro ⟨i⟩ w941877
      rw [w899777, w992562]
      exact B.w646036 i (fun hh => w941877 ((w920028 ⟨i⟩).2 hh))
    have hnzd : w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
        (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
      rw [w992562]
      exact w224341 w908729 B.w667821 s
    have hE : (w642662 π Z).ideal ⟨B.domain, w908729⟩
        = Ideal.span {B.w667821.v724479 s} := by
      rw [B.w667821.w301477 w908729 _ {s} (B.w040769 Z hs w993688)]
      simp
    have hL' : ∀ i ≤ m,
        Ideal.span {w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨s⟩ : ULift.{u, 0} (Fin mm)) ^ (m - i)} * (L i).ideal ⟨B.domain, w908729⟩ =
          Ideal.map φ (w307510 k i (A.ideal ⟨U', w658532⟩)) := by
      intro i hi
      have hmul : (w642662 π Z ^ (m - i) * L i).ideal ⟨B.domain, w908729⟩ =
          (w642662 π Z ^ (m - i)).ideal ⟨B.domain, w908729⟩ *
            (L i).ideal ⟨B.domain, w908729⟩ := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [w992562, ← Ideal.span_singleton_pow, ← hE, ← w144697, ← hmul,
        hL i hi,
        Scheme.IdealSheafData.w513275 _ π ⟨U', w658532⟩ ⟨B.domain, w908729⟩ w896707,
        w573642]
      rfl
    have key : w307510 k n ((L 0).ideal ⟨B.domain, w908729⟩) ≤
        ⨆ i, ⨆ _ : i ≤ n, w191813 k
          (Ideal.span {w165449.v724479 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨t⟩ : ULift.{u, 0} (Fin mm))}) (n - i) ((L i).ideal ⟨B.domain, w908729⟩) :=
      w165449.w346010
        k (ULift.{u, 0} (Fin mm)) Γ(X, U') Γ(X₁, B.domain) φ T ⟨s⟩ ⟨t⟩
        w941848 w660186 w890153 hout hnzd w646872 w136683 (A.ideal ⟨U', w658532⟩)
        (fun i => (L i).ideal ⟨B.domain, w908729⟩) m hL' n hn
    rw [w992562] at key
    rw [w573642]
    refine le_trans key ?_
    refine iSup_le fun i => ?_
    refine iSup_le fun hi => ?_
    have w795422 : w191813 k (Ideal.span {B.w667821.v724479 t}) (n - i)
          ((L i).ideal ⟨B.domain, w908729⟩) =
        (w376506 k (π ≫ p) (w138317 π Z H) (n - i) (L i)).ideal
          ⟨B.domain, w908729⟩ := by
      rw [w494254, hP]
    rw [w795422]
    exact Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      w376506 k (π ≫ p) (w138317 π Z H) (n - l) (L l)) i hi) _

theorem w011914
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (w937731 : w537593 p Z (H :: E)) (w523757 : H ≤ Z) (hπ : w718279 π Z)
    [QuasiCompact (w547425 π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      w642662 π Z ^ (m - l) * L l = (w636749 k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
    w636749 k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        w376506 k (π ≫ p) (w138317 π Z H) (n - l) (L l) := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
  show w636749 k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        w376506 k (π ≫ p) (w138317 π Z H) (n - l) (L l)
  have main : ∀ y : ↥X₁, ∃ V : X₁.affineOpens, y ∈ V.1 ∧
      (w636749 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            w376506 k (π ≫ p) (w138317 π Z H) (n - l) (L l)).ideal V := by
    intro y
    by_cases hy : π.base y ∈ Z.support
    · exact w551818
        k p π Z H E w937731 w523757 hπ A m L hL n hn y hy
    · have w072924 : y ∈ π ⁻¹ᵁ (Z.support.compl) := hy
      have : IsIso (π ∣_ (Z.support.compl)) :=
        w810514 hπ (Z.support.compl) (fun x hx => hx)
      obtain ⟨V, hyV, hVW, heq⟩ :=
        w945058 k p π (Z.support.compl) y w072924 n A
      refine ⟨V, hyV, ?_⟩
      have w736808 : (w642662 π Z).ideal V = ⊤ :=
        w833216 _ V.2
          (w955913 π Z (V : X₁.Opens) hVW)
      have w833823 : ∀ l, l ≤ m →
          (L l).ideal V = ((w636749 k p l A).comap π).ideal V := by
        intro l hl
        have hx : (w642662 π Z ^ (m - l) * L l).ideal V
            = ((w636749 k p l A).comap π).ideal V := by rw [hL l hl]
        have hmul : (w642662 π Z ^ (m - l) * L l).ideal V
            = (w642662 π Z ^ (m - l)).ideal V * (L l).ideal V := by
          simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
        rw [hmul, w144697, w736808, Ideal.top_pow, Ideal.top_mul] at hx
        exact hx
      have h0 : (L 0).ideal V = (A.comap π).ideal V := by
        have w783849 := w833823 0 (Nat.zero_le m)
        rwa [w022924] at w783849
      have w424931 : (w636749 k (π ≫ p) n (L 0)).ideal V = (L n).ideal V := by
        rw [w573642, h0,
          ← w573642 k (π ≫ p) n (A.comap π) V, ← heq, ← w833823 n hn]
      rw [w424931]
      have hmono := Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
        w376506 k (π ≫ p) (w138317 π Z H) (n - l) (L l)) n
        (le_refl n)) V
      rwa [Nat.sub_self, w332671] at hmono
  exact w868422 main

end w947660
