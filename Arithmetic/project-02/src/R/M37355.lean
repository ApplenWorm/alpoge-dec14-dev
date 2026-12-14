import Mathlib
import R.M86160
import R.M88175
import R.M73645
import R.M97060
import R.M33473
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w887078 {k : Type u} [Field k] {B : Type u} [CommRing B]
    [Algebra k B] (I : Ideal B) (y₁ y₂ f a b : B) (δ₁ δ₂ : Derivation k B B)
    (hf : f ∈ I) (hy₁ : y₁ = a * f) (hy₂ : y₂ = b * f)
    (w341140 : δ₁ y₁ = 1) (w824796 : δ₁ y₂ = 0) (w240154 : δ₂ y₁ = 0) (w810077 : δ₂ y₂ = 1) :
    (1 : B) ∈ I := by
  have w119866 : (Ideal.Quotient.mk I) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have key : ∀ (δ : Derivation k B B) (c : B),
      (Ideal.Quotient.mk I) (δ (c * f)) =
        (Ideal.Quotient.mk I) c * (Ideal.Quotient.mk I) (δ f) := by
    intro δ c
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, w119866,
      zero_mul, add_zero]
  have w760174 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f) = 1 := by
    rw [← key δ₁ a, ← hy₁, w341140, map_one]
  have w169780 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f) = 0 := by
    rw [← key δ₂ a, ← hy₁, w240154, map_zero]
  have w549778 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f) = 0 := by
    rw [← key δ₁ b, ← hy₂, w824796, map_zero]
  have w113611 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f) = 1 := by
    rw [← key δ₂ b, ← hy₂, w810077, map_one]
  have w313712 : (1 : B ⧸ I) = 0 := by
    calc (1 : B ⧸ I)
        = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f)) := by
          rw [w760174, w113611, one_mul]
      _ = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f)) := by ring
      _ = 0 := by rw [w169780, w549778, mul_zero]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  rw [map_one]
  exact w313712

private theorem w076831 {k : Type u} [Field k] {m : ℕ} {B : Type u} [CommRing B]
    [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) B] [Algebra k B]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) B]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) B]
    (I : Ideal B) (h : B) (hI : I = Ideal.span ({h} : Set B))
    (j₁ j₂ : Fin m) (w713276 : j₁ ≠ j₂)
    (hm1 : w165449.v724479 k (ULift.{u} (Fin m)) B (ULift.up j₁) ∈ I)
    (w304552 : w165449.v724479 k (ULift.{u} (Fin m)) B (ULift.up j₂) ∈ I) :
    (1 : B) ∈ I := by
  have hh : h ∈ I := by
    rw [hI]; exact Ideal.mem_span_singleton_self h
  rw [hI] at hm1 w304552
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp w304552
  have hne' : (ULift.up j₁ : ULift.{u} (Fin m)) ≠ ULift.up j₂ := fun hc =>
    w713276 (congrArg ULift.down hc)
  exact w887078 I _ _ h a b
    (w165449.w175951 k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (w165449.w175951 k (ULift.{u} (Fin m)) B (ULift.up j₂))
    hh ha.symm hb.symm
    (w165449.w486789 k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (w165449.w484034 k (ULift.{u} (Fin m)) B _ _ hne')
    (w165449.w484034 k (ULift.{u} (Fin m)) B _ _ hne'.symm)
    (w165449.w486789 k (ULift.{u} (Fin m)) B (ULift.up j₂))

private theorem w518312 {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : D.ideal W₁ = ⊥) : D.ideal W₂ = ⊥ := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

private theorem w181348 {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : ∃ f, D.ideal W₂ = Ideal.span ({f} : Set Γ(X, (W₂ : X.Opens)))) :
    ∃ f, D.ideal W₁ = Ideal.span ({f} : Set Γ(X, (W₁ : X.Opens))) := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

theorem w087100 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : w208929 p D) (x : X) (hx : x ∈ D.support) :
    ∃ (U : X.Opens) (m : ℕ) (c : w624375 p U m) (j : Fin m),
      x ∈ U ∧ w360251 D U = c.w230504 ({j} : Finset (Fin m)) := by
  rw [w887372] at hD
  obtain ⟨w846563, w387345⟩ := hD
  have : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := w387345
  obtain ⟨U, m, c, S, hxU, hU, w641463⟩ := w089691 p D x hx
  have w547959 : D.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (S : Set (Fin m))) :=
    c.w301477 hU D S w641463
  obtain ⟨V, f, hxV, w955080, w072954⟩ := w846563 x
  obtain ⟨g, g', hgg', hxg⟩ := exists_basicOpen_le_affine_inter hU V.2 x ⟨hxU, hxV⟩
  have w799750 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have w141635 : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
      (D.ideal ⟨U, hU⟩) = D.ideal ⟨X.basicOpen g, w799750⟩ :=
    D.map_ideal_basicOpen ⟨U, hU⟩ g
  have w477261 : D.ideal ⟨X.basicOpen g, w799750⟩ =
      Ideal.span ((fun j : Fin m =>
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.v724479 j)) ''
          (S : Set (Fin m))) := by
    rw [← w141635, w547959, Ideal.map_span, ← Set.image_comp]
    rfl
  have w218006 : x ∈ X.basicOpen g' := hgg' ▸ hxg
  have w428092 := D.map_ideal_basicOpen V g'
  rw [w072954, Ideal.map_span, Set.image_singleton] at w428092
  have w901280 : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with rfl | w713276
    · exfalso
      have h0 : D.ideal ⟨X.basicOpen g, w799750⟩ = ⊥ := by
        rw [w477261]; simp
      have w918091 : D.ideal (X.affineBasicOpen g') = ⊥ :=
        w518312 D ⟨X.basicOpen g, w799750⟩ (X.affineBasicOpen g') hgg' h0
      have hfzero := Ideal.span_singleton_eq_bot.mp (w428092.trans w918091)
      have w678969 : IsLocalization.Away g' Γ(X, X.basicOpen g') :=
        V.2.isLocalization_basicOpen g'
      have w741467 : algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f = 0 := hfzero
      obtain ⟨cc, hcc⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers g')
          Γ(X, X.basicOpen g')).mp (show
            algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f =
              algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') 0 by
            rw [w741467, map_zero])
      have hz : (cc : Γ(X, (V : X.Opens))) = 0 :=
        (mem_nonZeroDivisors_iff.mp w955080).2 _ (by rw [hcc, mul_zero])
      have hunit : IsUnit (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g')
          (cc : Γ(X, (V : X.Opens)))) :=
        IsLocalization.map_units Γ(X, X.basicOpen g') cc
      rw [hz, map_zero] at hunit
      have w254759 : (0 : Γ(X, X.basicOpen g')) = 1 := isUnit_zero_iff.mp hunit
      have w754179 : (0 : X.presheaf.stalk x) = 1 := by
        have hq := congrArg (X.presheaf.germ (X.basicOpen g') x w218006).hom w254759
        rwa [map_zero, map_one] at hq
      exact zero_ne_one w754179
    · exact w713276
  have w568529 : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂
    by_contra w713276
    obtain ⟨h, hI⟩ : ∃ h, D.ideal ⟨X.basicOpen g, w799750⟩ =
        Ideal.span ({h} : Set Γ(X, X.basicOpen g)) :=
      w181348 D ⟨X.basicOpen g, w799750⟩ (X.affineBasicOpen g') hgg'
        ⟨_, w428092.symm⟩
    let w949198 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
      (((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.w501774).toAlgebra
    let w167236 : Algebra k Γ(X, X.basicOpen g) :=
      ((((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.w501774).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)).toAlgebra
    have w127378 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => by
        rw [MvPolynomial.algebraMap_eq]
        rfl
    let w688131 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
    have w491820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
      c.w808649 hU
    have w867633 : IsScalarTower (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have w462399 : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    have w728466 : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
    have w733603 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g)
    have w721131 : ∀ j : Fin m,
        w165449.v724479 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j) =
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.v724479 j) := by
      intro j
      rw [w165449.w581783]
      show (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
          (c.w501774 (MvPolynomial.X (ULift.up j))) = _
      rw [c.w162317]
    have hm1 : w165449.v724479 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₁) ∈
        D.ideal ⟨X.basicOpen g, w799750⟩ := by
      rw [w721131, w477261]
      exact Ideal.subset_span ⟨j₁, hj₁, rfl⟩
    have w304552 : w165449.v724479 k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₂) ∈
        D.ideal ⟨X.basicOpen g, w799750⟩ := by
      rw [w721131, w477261]
      exact Ideal.subset_span ⟨j₂, hj₂, rfl⟩
    have w313712 : (1 : Γ(X, X.basicOpen g)) ∈ D.ideal ⟨X.basicOpen g, w799750⟩ :=
      w076831 (D.ideal ⟨X.basicOpen g, w799750⟩) h hI j₁ j₂ w713276 hm1 w304552
    have htop : D.ideal ⟨X.basicOpen g, w799750⟩ = ⊤ := (Ideal.eq_top_iff_one _).mpr w313712
    have hle := w644406 D w799750 hxg hx
    rw [htop] at hle
    exact (w799750.primeIdealOf ⟨x, hxg⟩).isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨j, hj⟩ :=
    Finset.card_eq_one.mp
      (le_antisymm (Finset.card_le_one.mpr w568529) (Finset.card_pos.mpr w901280))
  exact ⟨U, m, c, j, hxU, by rw [w641463, hj]⟩

theorem w570192 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : w208929 p D) :
    w059955 p [D] := by
  rw [w992416]
  refine ⟨?_, fun x => ?_⟩
  · intro D' hD'
    simp only [List.mem_singleton] at hD'
    subst hD'
    exact hD
  · by_cases hx : x ∈ D.support
    · obtain ⟨U, m, c, j, hxU, w641463⟩ :=
        w087100 p D hD x hx
      refine ⟨U, hxU, m, c, fun _ => some j, ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        simp only [List.length_singleton] at hi hi'
        omega
      · intro i hi hnone
        simp at hnone
      · intro i hi t ht
        have w271128 : t = j := (Option.some.inj ht).symm
        subst w271128
        have w802658 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst w802658
        simpa using w641463
    · obtain ⟨U, m, hxU, hUW, w581553, hc⟩ :=
        w575558 p x
          (⟨((D.support : Set X))ᶜ, D.support.2.isOpen_compl⟩ : X.Opens) hx
      obtain ⟨c⟩ := hc
      have hbot : (D.comap U.ι).support = ⊥ := by
        rw [Scheme.IdealSheafData.support_comap]
        refine le_antisymm ?_ bot_le
        intro y hy
        have h1 : U.ι.base y ∈ D.support := hy
        have h2 : U.ι.base y ∈ (U : Set ↥X) := by
          rw [← Scheme.Opens.range_ι U]
          exact Set.mem_range_self y
        exact absurd h1 (hUW h2)
      have htop : w360251 D U = ⊤ := by
        rw [w830706]
        exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hbot
      refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
      · intro i hi i' hi' t ht _
        simp at ht
      · intro i hi _
        have w802658 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst w802658
        simpa using htop
      · intro i hi t ht
        simp at ht

end w947660
