import Mathlib
import R.M86160
import R.M88175
import R.M97060
import R.M70167
import R.M26590
import R.M90830
import R.M29553
import R.M95754
import R.M80962
import R.M88869
import R.M10459
import R.M10864

universe u

open AlgebraicGeometry CategoryTheory

namespace w947660

private theorem w894152 {X : Scheme.{u}} (g : ℕ → X.IdealSheafData) (l : List ℕ)
    (U : X.affineOpens) :
    ((l.map g).prod).ideal U = (l.map (fun j => (g j).ideal U)).prod := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top,
        Scheme.IdealSheafData.ideal_top]
      exact Ideal.one_eq_top.symm
  | cons a t ih =>
      have hmul : ((g a) * (t.map g).prod).ideal U
          = (g a).ideal U * ((t.map g).prod).ideal U := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hmul, ih]

private theorem w630133 {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ℕ → Ideal R) (n : ℕ) :
    Ideal.map φ (∏ j ∈ Finset.range n, g j) = ∏ j ∈ Finset.range n, Ideal.map φ (g j) :=
  map_prod (Ideal.mapHom φ) g (Finset.range n)

private theorem w213540 (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m : ℕ)
    (c : ℕ → ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (w307510 k j J) = w307510 k j (Ideal.map φ J)) :
    Ideal.map φ (w972769 k J m c) = w972769 k (Ideal.map φ J) m c := by
  rw [w503428, w503428, w630133]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Ideal.map_pow, h j]

private theorem w114143 (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m s : ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (w307510 k j J) = w307510 k j (Ideal.map φ J)) :
    Ideal.map φ (w029786 k J m s) = w029786 k (Ideal.map φ J) m s := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine (w566061 k J m s _).mpr ?_
    intro c hc
    rw [← Ideal.map_le_iff_le_comap, w213540 k φ J m c h]
    exact w234303 k (Ideal.map φ J) m s c hc
  · refine (w566061 k (Ideal.map φ J) m s _).mpr ?_
    intro c hc
    rw [← w213540 k φ J m c h]
    exact Ideal.map_mono (w234303 k J m s c hc)

private theorem w509878 (k : Type u) [CommRing k] {S : Type u}
    [CommRing S] [Algebra k S] (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (w307510 k (m - 1) J) ^ t ≤ w029786 k J m t := by
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : m - (m - 1) = 1 := by omega
  have hmono : w972769 k J m (fun j => if j = m - 1 then t else 0)
      = (w307510 k (m - 1) J) ^ t := by
    rw [w503428]
    refine (Finset.prod_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp
  have hw : w129238 m (fun j => if j = m - 1 then t else 0) = t := by
    rw [w831826]
    refine (Finset.sum_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp [h1]
  rw [← hmono]
  exact w234303 k J m t _ (le_of_eq hw.symm)

private theorem w289880 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (c : ℕ → ℕ) (U : X.affineOpens) :
    (((List.range m).map (fun j => w636749 k p j I ^ (c j))).prod).ideal U =
      @w972769 k _ _ _ (w574930 k p U.1) (I.ideal U) m c := by
  have w462571 : ∀ (J : X.IdealSheafData) (n : ℕ), (J ^ n).ideal U = (J.ideal U) ^ n := by
    intro J n
    exact congrFun (show (J ^ n).ideal = J.ideal ^ n by
      rw [Scheme.IdealSheafData.ideal_pow]) U
  have key : ((List.range m).map
        (fun j =>
          (@w307510 k _ Γ(X, U.1) _ (w574930 k p U.1) j (I.ideal U)) ^ c j)).prod
      = @w972769 k _ Γ(X, U.1) _ (w574930 k p U.1) (I.ideal U) m c :=
    w602139 _ m
  simp only [w894152, w462571, w573642]
  exact key

private theorem w005293 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@w029786 k _ _ _ (w574930 k p U.1) (I.ideal U) m s) =
        @w029786 k _ _ _ (w574930 k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) m s := by
  intro U f
  let w146699 : Algebra k Γ(X, U.1) := w574930 k p U.1
  let w991407 : Algebra k Γ(X, X.basicOpen f) := w574930 k p (X.basicOpen f)
  have hI : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have hd : ∀ j : ℕ,
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@w307510 k _ Γ(X, U.1) _ w146699 j (I.ideal U)) =
        @w307510 k _ Γ(X, X.basicOpen f) _ w991407 j
          (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U)) := by
    intro j
    have h1 := (w636749 k p j I).map_ideal_basicOpen U f
    rw [w573642, w573642] at h1
    exact h1.trans (congrArg (@w307510 k _ Γ(X, X.basicOpen f) _ w991407 j) hI.symm)
  have h2 := @w114143 k _ Γ(X, U.1) Γ(X, X.basicOpen f) _ _ w146699 w991407
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) m s hd
  exact h2.trans (congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    @w029786 k _ Γ(X, X.basicOpen f) _ w991407 J m s) hI)

private noncomputable def w862936 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    X.IdealSheafData where
  ideal U := @w029786 k _ _ _ (w574930 k p U.1) (I.ideal U) m s
  map_ideal_basicOpen := w005293 k p I m s

@[simp] theorem w685989 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) (U : X.affineOpens) :
    (w392226 k p I m s).ideal U =
      @w029786 k _ _ _ (w574930 k p U.1) (I.ideal U) m s := by
  refine le_antisymm ?_ ?_
  · have hle : w392226 k p I m s ≤ w862936 k p I m s := by
      rw [w616736]
      refine iSup_le fun c => ?_
      have key : ∀ V : X.affineOpens,
          (((List.range m).map (fun j => w636749 k p j I ^ (c.1 j))).prod).ideal V ≤
            (w862936 k p I m s).ideal V := by
        intro V
        rw [w289880 k p I m c.1 V]
        exact @w234303 k _ Γ(X, V.1) _ (w574930 k p V.1)
          (I.ideal V) m s c.1 c.2
      exact key
    exact hle U
  · refine (@w566061 k _ Γ(X, U.1) _ (w574930 k p U.1)
      (I.ideal U) m s _).mpr ?_
    intro c hc
    rw [← w289880 k p I m c U]
    have hmono : ((List.range m).map (fun j => w636749 k p j I ^ (c j))).prod ≤
        w392226 k p I m s := by
      rw [w616736]
      exact le_iSup (fun d : {d : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * d j} =>
        ((List.range m).map (fun j => w636749 k p j I ^ (d.1 j))).prod) ⟨c, hc⟩
    exact hmono U

private theorem w306377 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (w636749 k p (m - 1) I) ^ t ≤ w392226 k p I m t := by
  have h : ∀ U : X.affineOpens,
      ((w636749 k p (m - 1) I) ^ t).ideal U ≤ (w392226 k p I m t).ideal U := by
    intro U
    have w462571 : ((w636749 k p (m - 1) I) ^ t).ideal U
        = ((w636749 k p (m - 1) I).ideal U) ^ t :=
      congrFun (show ((w636749 k p (m - 1) I) ^ t).ideal
          = (w636749 k p (m - 1) I).ideal ^ t by
        rw [Scheme.IdealSheafData.ideal_pow]) U
    rw [w462571, w573642, w685989]
    exact @w509878 k _ Γ(X, U.1) _ (w574930 k p U.1)
      (I.ideal U) m hm t
  exact h

private theorem w851779 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    w392226 k p I m 1 = w636749 k p (m - 1) I := by
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (w392226 k p I m 1).ideal U ≤ (w636749 k p (m - 1) I).ideal U := by
      intro U
      rw [w685989, w573642]
      exact @w699771 k _ Γ(X, U.1) _ (w574930 k p U.1) (I.ideal U) m hm
    exact h
  · have h := w306377 k p I m hm 1
    rwa [pow_one] at h

theorem w701586 : w439715.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (w589244 k p (w392226 k p I m (s + 1))).ideal U ≤
          (w392226 k p I m s).ideal U := by
      intro U
      rw [w281606, w685989, w685989]
      exact @w075258 k _ Γ(X, U.1) _ (w574930 k p U.1)
        (I.ideal U) m s
    exact h
  · rw [w199821]
    intro x
    have w472461 : w900427 I x ≤ (m : ℕ∞) := hmax.w916535 x
    rcases eq_or_lt_of_le w472461 with heq | hlt
    · obtain ⟨U, hU, hxU, n, c, j, w171211, -⟩ := w487909 k p I hm x heq
      have w721131 : c.v724479 j ∈ (w054139 k p I m).ideal ⟨U, hU⟩ :=
        (w945913 k p I m hU c j).mp w171211
      rw [w751085] at w721131
      have hle : @w029786 k _ Γ(X, U) _ (w574930 k p U) (I.ideal ⟨U, hU⟩) m s ≤
          @w516337 k _ Γ(X, U) _ (w574930 k p U)
            (@w029786 k _ Γ(X, U) _ (w574930 k p U)
              (I.ideal ⟨U, hU⟩) m (s + 1)) := by
        let w146699 : Algebra k Γ(X, U) := w574930 k p U
        let w468864 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
        have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.v648322
        have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
          c.w808649 hU
        let w190858 : Algebra ℚ Γ(X, U) :=
          RingHom.toAlgebra ((algebraMap k Γ(X, U)).comp (algebraMap ℚ k))
        have hδ : w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)
            (c.v724479 j) = 1 := by
          rw [← w624375.w603858 c j]
          exact w165449.w486789 k (ULift.{u} (Fin n)) Γ(X, U)
            (ULift.up j)
        exact w414003 k (I.ideal ⟨U, hU⟩) m hm w721131
          (w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)) hδ s
      rw [w259104 (w392226 k p I m s) x ⟨U, hU⟩ hxU,
        w259104 (w589244 k p (w392226 k p I m (s + 1))) x ⟨U, hU⟩ hxU]
      refine Ideal.map_mono ?_
      simp only [w685989, w281606]
      exact hle
    · have w871320 : x ∉ (w636749 k p (m - 1) I).support := by
        intro hc
        have hmem : x ∈ w185976 I m := by
          rw [← w094262 k p I hm]
          exact hc
        exact absurd ((w995370 I m x).mp hmem) (not_le.mpr hlt)
      have htop : w787969 (w636749 k p (m - 1) I) x = ⊤ :=
        not_not.mp fun hne2 => w871320 ((w784718 _ x).mpr hne2)
      have h1 : w787969 ((w636749 k p (m - 1) I) ^ (s + 1)) x = ⊤ := by
        rw [w519673, htop, ← Ideal.one_eq_top, one_pow]
      have h2 : w787969 (w392226 k p I m (s + 1)) x ≤
          w787969 (w589244 k p (w392226 k p I m (s + 1))) x :=
        w249284 (w932152 k p (w392226 k p I m (s + 1))) x
      have h3 : (⊤ : Ideal _) ≤
          w787969 (w589244 k p (w392226 k p I m (s + 1))) x := by
        rw [← h1]
        exact le_trans
          (w249284 (w306377 k p I m hm (s + 1)) x) h2
      exact le_trans le_top h3

theorem w718269 : w140474.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s hs
  have h3 : ∀ t : ℕ, w589244 k p (w392226 k p I m (t + 1)) = w392226 k p I m t :=
    w701586 k X p I m hm hmax
  have step : ∀ j t : ℕ, j ≤ t →
      w636749 k p j (w392226 k p I m t) = w392226 k p I m (t - j) := by
    intro j
    induction j with
    | zero =>
        intro t _
        rw [w022924, Nat.sub_zero]
    | succ n ih =>
        intro t ht
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hn : n ≤ t' := by omega
        have he : t' + 1 - (n + 1) = t' - n := by omega
        rw [he, w608457 k p n 1 (w392226 k p I m (t' + 1)),
          w129169, h3 t', ih t' hn]
  have w424931 := step (s - 1) s (by omega)
  have w441559 : s - (s - 1) = 1 := by omega
  rw [w424931, w441559, w851779 k p I m hm]

theorem w857127 :
    w473713.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s hs
  have key : ∀ U : X.affineOpens,
      ((w636749 k p (s - 1) (w392226 k p I m s)) *
          w589244 k p (w392226 k p I m s)).ideal U ≤
        (w392226 k p I m s).ideal U := by
    intro U
    have hmul : ((w636749 k p (s - 1) (w392226 k p I m s)) *
          w589244 k p (w392226 k p I m s)).ideal U =
        (w636749 k p (s - 1) (w392226 k p I m s)).ideal U *
          (w589244 k p (w392226 k p I m s)).ideal U := by
      simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    rw [hmul, w573642, w281606, w685989]
    exact @w810121 k _ Γ(X, U.1) _ (w574930 k p U.1) (I.ideal U) m s hs
  exact key

end w947660
