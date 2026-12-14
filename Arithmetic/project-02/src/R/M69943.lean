import Mathlib
import R.M20593
import R.M25534
import R.M68617
import R.M86799
import R.M86160
import R.M67315
import R.M97060
import R.M90830
import R.M29553
import R.M12810
import R.M91027
import R.M37445
import R.M83030
import R.M42939
import R.M20838
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w631465 {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {x : ↥X} (hx : x ∈ V) (f : Γ(X, V)) :
    x ∈ X.basicOpen f ↔ f ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (hV.primeIdealOf ⟨x, hx⟩) ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen f ↔ x ∈ X.basicOpen f := by
    show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f ↔ _
    rw [h1]
  rw [← h2, hV.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen f _

private theorem w510448 {X : Scheme.{u}} (I : X.IdealSheafData) {V : X.Opens}
    (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hfP
    exact h f hf ((w631465 hV hx f).mpr hfP)
  · intro h f hf hb
    exact (w631465 hV hx f).mp hb (h (SetLike.mem_coe.mp hf))

private theorem w896606 {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I) :
    ∀ (n : ℕ) (u : R), u * g ^ n ∈ I → u ∈ I := by
  intro n
  induction n with
  | zero =>
      intro u h
      simpa using h
  | succ n ih =>
      intro u h
      refine ih u (hnzd _ ?_)
      have e : g * (u * g ^ n) = u * g ^ (n + 1) := by ring
      rw [e]
      exact h

private theorem w151529 {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I)
    (P : Ideal R) (hP : P.IsPrime) (hIP : I ≤ P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ g ∉ Q := by
  classical
  have h1P : (1 : R) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  let M : Submonoid R :=
    { carrier := {x : R | ∃ (u : R) (n : ℕ), u ∉ P ∧ x = u * g ^ n}
      mul_mem' := by
        rintro x y ⟨u, n, hu, rfl⟩ ⟨v, l, w573381, rfl⟩
        refine ⟨u * v, n + l, ?_, by ring⟩
        intro h
        rcases hP.mem_or_mem h with h' | h'
        · exact hu h'
        · exact w573381 h'
      one_mem' := ⟨1, 0, h1P, by ring⟩ }
  have hdisj : Disjoint (I : Set R) (M : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨u, n, hu, rfl⟩
    exact hu (hIP (w896606 I g hnzd n u hxI))
  obtain ⟨Q, hQ, hIQ, w187120⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  refine ⟨Q, hQ, hIQ, ?_, ?_⟩
  · intro x hx
    by_contra hxP
    exact Set.disjoint_left.mp w187120 hx ⟨x, 0, hxP, by ring⟩
  · intro hg
    exact Set.disjoint_left.mp w187120 hg ⟨1, 1, h1P, by ring⟩

private theorem w951427 {P A : Type u} [CommRing P] [CommRing A]
    {f : P →+* A} (hf : f.Etale) (I : Ideal P) (w : P)
    (hw : ∀ a b : P ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    w263189 hf I
  let _ : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have : Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I) := hg
  have : Module.Flat (P ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have w387345 : ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = (0 : A ⧸ Ideal.map f I) := by
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    exact hy
  have w109371 : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have hreg : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := w109371.of_flat
  have w579418 : (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    refine hreg ?_
    show ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = ((Ideal.Quotient.mk I) w) • (0 : A ⧸ Ideal.map f I)
    rw [smul_zero]
    exact w387345
  exact Ideal.Quotient.eq_zero_iff_mem.mp w579418

private theorem w613124 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) {s : Fin m} (hs : s ∉ S) (r : MvPolynomial (ULift.{u} (Fin m)) k)
    (h : MvPolynomial.X (ULift.up.{u} s) * r ∈ w234372 k m S) :
    r ∈ w234372 k m S := by
  classical
  obtain ⟨ψ, w225531, w727592⟩ :
      ∃ ψ : MvPolynomial (ULift.{u} (Fin m)) k →+* MvPolynomial (ULift.{u} (Fin m)) k,
        (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        (∀ j : Fin m, ψ (MvPolynomial.X (ULift.up.{u} j))
          = if j ∈ S then 0 else MvPolynomial.X (ULift.up.{u} j)) := by
    refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : ULift.{u} (Fin m) =>
        if i.down ∈ S then (0 : MvPolynomial (ULift.{u} (Fin m)) k)
        else MvPolynomial.X i), ?_, ?_⟩
    · intro a
      simp
    · intro j
      simp
  have w441061 : w234372 k m S ≤ RingHom.ker ψ := by
    rw [w128603, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hz : ψ (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
      rw [w727592 j]
      exact if_pos (Finset.mem_coe.mp hj)
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr hz)
  have key : (Ideal.Quotient.mk (w234372 k m S)).comp ψ
      = Ideal.Quotient.mk (w234372 k m S) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, w225531]
    · intro i
      obtain ⟨j⟩ := i
      rw [RingHom.comp_apply, w727592 j]
      by_cases hi : j ∈ S
      · rw [if_pos hi, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (w495795 k m S hi)).symm
      · rw [if_neg hi]
  have h0 : ψ (MvPolynomial.X (ULift.up.{u} s) * r) = 0 :=
    RingHom.mem_ker.mp (w441061 h)
  rw [map_mul, w727592 s, if_neg hs] at h0
  have w822548 : (MvPolynomial.X (ULift.up.{u} s) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have w183767 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 w822548
    · exact h1
  have hfin := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, w183767, map_zero] at hfin
  exact Ideal.Quotient.eq_zero_iff_mem.mp hfin.symm

private theorem w968379 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : w624375 p V m) (Z D : X.IdealSheafData) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∉ S) (w512847 : w360251 Z V = c.w230504 S)
    (hD : w360251 D V = c.w230504 {s})
    (ξ : ↥X) (w485426 : ξ ∈ V) (w348388 : ξ ∈ Z.support) (w215220 : ξ ∈ D.support)
    (w159613 : ∀ η : ↥X, η ∈ Z.support → ξ ∈ closure ({η} : Set ↥X) → η ∈ D.support) : False := by
  classical
  have w094024 : Ideal.map c.w501774 (w234372 k m S) = Z.ideal ⟨V, hV⟩ :=
    c.w684096 hV Z S w512847
  have hID : Ideal.map c.w501774 (w234372 k m {s}) = D.ideal ⟨V, hV⟩ :=
    c.w684096 hV D {s} hD
  have w993467 : D.ideal ⟨V, hV⟩ = Ideal.span {c.v724479 s} := by
    rw [← hID, w128603, Finset.coe_singleton, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, c.w162317]
  have hnzd : ∀ x : Γ(X, V), c.v724479 s * x ∈ Z.ideal ⟨V, hV⟩ → x ∈ Z.ideal ⟨V, hV⟩ := by
    intro x hx
    rw [← w094024] at hx ⊢
    refine w951427 (c.w042043 hV) (w234372 k m S)
      (MvPolynomial.X (ULift.up.{u} s)) ?_ x ?_
    · intro A B hAB
      obtain ⟨A', rfl⟩ := Ideal.Quotient.mk_surjective A
      obtain ⟨B', rfl⟩ := Ideal.Quotient.mk_surjective B
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hAB
      exact Ideal.Quotient.eq.mpr (w613124 k m S hs (A' - B') hAB)
    · rw [c.w162317]
      exact hx
  have hIP : Z.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨ξ, w485426⟩).asIdeal :=
    (w510448 Z hV w485426).mp w348388
  obtain ⟨Q, hQp, hIQ, hQP, w298011⟩ :=
    w151529 (Z.ideal ⟨V, hV⟩) (c.v724479 s) hnzd
      (hV.primeIdealOf ⟨ξ, w485426⟩).asIdeal (hV.primeIdealOf ⟨ξ, w485426⟩).isPrime hIP
  obtain ⟨q, w071167⟩ : ∃ q : PrimeSpectrum Γ(X, V), q.asIdeal = Q := ⟨⟨Q, hQp⟩, rfl⟩
  have hrange : hV.fromSpec.base q ∈ V := by
    have h0 : hV.fromSpec.base q ∈ Set.range ⇑hV.fromSpec.base := ⟨q, rfl⟩
    rw [hV.range_fromSpec] at h0
    exact h0
  have w931161 : hV.primeIdealOf ⟨hV.fromSpec.base q, hrange⟩ = q := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hV.fromSpec_primeIdealOf]
  have w010039 : hV.fromSpec.base q ∈ Z.support := by
    rw [w510448 Z hV hrange, w931161, w071167]
    exact hIQ
  have hspec : ξ ∈ closure ({hV.fromSpec.base q} : Set ↥X) := by
    have hle : q.asIdeal ≤ (hV.primeIdealOf ⟨ξ, w485426⟩).asIdeal := by
      rw [w071167]
      exact hQP
    have h1 : q ⤳ hV.primeIdealOf ⟨ξ, w485426⟩ := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have h2 := h1.map hV.fromSpec.base.hom.continuous
    rw [hV.fromSpec_primeIdealOf] at h2
    exact specializes_iff_mem_closure.mp h2
  have w282593 := w159613 _ w010039 hspec
  rw [w510448 D hV hrange, w931161, w993467, w071167] at w282593
  exact w298011 (w282593 (Ideal.mem_span_singleton_self _))

private theorem w664609 (T : w933046.{u}) (hT : T.v225906)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ v932612 T.boundary J) (i : Fin T.boundary.length) (hi : i ∉ J)
    (hsub : C ⊆ ((T.boundary.get i).support : Set ↥T.scheme)) : False := by
  classical
  obtain ⟨hirr, w535141, hmax⟩ := hC
  have w820398 : IsIrreducible C := hirr
  have hclosed : IsClosed C :=
    w269849 (w265349 T.boundary J) w820398 w535141 hmax
  have hgen : closure ({w820398.genericPoint} : Set ↥T.scheme) = C := by
    have h : closure ({w820398.genericPoint} : Set ↥T.scheme) = closure C :=
      w820398.genericPoint_closure_eq
    rw [h, hclosed.closure_eq]
  have w263042 : w820398.genericPoint ∈ C := IsGenericPoint.mem hgen
  have w901335 : w820398.genericPoint ∈ (w265349 T.boundary J).support := w535141 w263042
  have w346240 : w820398.genericPoint ∈ (T.boundary.get i).support := hsub w263042
  obtain ⟨U, w104056, m, c, a, hinj, hnone, hsome⟩ := hT.w240350.2 w820398.genericPoint
  obtain ⟨V, hV0, w357375, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens w104056
  have hV : IsAffineOpen V := hV0
  have key : ∀ j : Fin T.boundary.length, w820398.genericPoint ∈ (T.boundary.get j).support →
      ∃ t : Fin m, a (j : ℕ) = some t ∧
        w360251 (T.boundary.get j) V = (c.v243971 hVU).w230504 {t} := by
    intro j hj
    cases hA : a (j : ℕ) with
    | none =>
        exfalso
        have h1 : w360251 (T.boundary[(j : ℕ)]'j.isLt) U = ⊤ := hnone (j : ℕ) j.isLt hA
        have h2 : w360251 (T.boundary.get j) U = ⊤ := by
          rw [List.get_eq_getElem]
          exact h1
        exact w042609 (T.boundary.get j) U h2
          w820398.genericPoint w104056 hj
    | some t =>
        refine ⟨t, rfl, ?_⟩
        have h1 : w360251 (T.boundary[(j : ℕ)]'j.isLt) U = c.w230504 {t} :=
          hsome (j : ℕ) j.isLt t hA
        have h2 : w360251 (T.boundary.get j) U = c.w230504 {t} := by
          rw [List.get_eq_getElem]
          exact h1
        exact w575961 hVU c (T.boundary.get j) {t} h2
  have w924582 : ∀ j ∈ J, w820398.genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    refine Scheme.IdealSheafData.support_antitone ?_ w901335
    rw [w303932]
    exact le_biSup T.boundary.get hj
  obtain ⟨w233073, hsi, w793388⟩ := key i w346240
  obtain ⟨S, w903681⟩ :
      ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t : Fin m => ∃ j ∈ J, a (j : ℕ) = some t), by
      intro t
      simp⟩
  have w821683 : w233073 ∉ S := by
    intro hmem
    obtain ⟨j, hj, haj⟩ := (w903681 w233073).mp hmem
    have w107972 : (i : ℕ) = (j : ℕ) := hinj (i : ℕ) i.isLt (j : ℕ) j.isLt w233073 hsi haj
    have hij : i = j := Fin.eq_of_val_eq w107972
    exact hi (by rw [hij]; exact hj)
  have w259312 : w360251 (w265349 T.boundary J) V = (c.v243971 hVU).w230504 S := by
    have w521748 : w360251 (w265349 T.boundary J) V
        = ⨆ j ∈ J, w360251 (T.boundary.get j) V := by
      rw [w303932]
      exact w120771.w040572 V T.boundary.get J
    have hcb : (c.v243971 hVU).w230504 S = ⨆ t ∈ S, (c.v243971 hVU).w230504 {t} :=
      w120771.w335881 T.w011900 V m (c.v243971 hVU) S
    rw [w521748, hcb]
    refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun t ht => ?_)
    · obtain ⟨t, hat, hres⟩ := key j (w924582 j hj)
      rw [hres]
      exact le_biSup (fun t : Fin m => (c.v243971 hVU).w230504 {t})
        ((w903681 t).mpr ⟨j, hj, hat⟩)
    · obtain ⟨j, hj, hat⟩ := (w903681 t).mp ht
      obtain ⟨t', w740315, hres⟩ := key j (w924582 j hj)
      have w654578 : t = t' := Option.some.inj (hat.symm.trans w740315)
      rw [w654578, ← hres]
      exact le_biSup (fun j : Fin T.boundary.length => w360251 (T.boundary.get j) V) hj
  refine w968379 hV (c.v243971 hVU) (w265349 T.boundary J) (T.boundary.get i)
    S w233073 w821683 w259312 w793388 w820398.genericPoint w357375 w901335 w346240 ?_
  intro η w010039 w346299
  have w475199 : IsIrreducible (closure ({η} : Set ↥T.scheme)) := isIrreducible_singleton.closure
  have hs1 : C ⊆ closure ({η} : Set ↥T.scheme) := by
    rw [← hgen]
    exact closure_minimal (Set.singleton_subset_iff.mpr w346299) isClosed_closure
  have w344415 : closure ({η} : Set ↥T.scheme)
      ⊆ ((w265349 T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr w010039)
      (w265349 T.boundary J).support.2
  have heq : closure ({η} : Set ↥T.scheme) = C := hmax _ w475199 hs1 w344415
  have w564544 : η ∈ C := by
    rw [← heq]
    exact subset_closure (Set.mem_singleton η)
  exact hsub w564544

theorem w285878 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ C ∈ v932612 T.boundary J,
        ∀ (i : Fin T.boundary.length),
          C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J := by
  intro T hT J C hC i
  constructor
  · intro hsub
    by_contra hi
    exact w664609 T hT J C hC i hi hsub
  · intro hi x hx
    have hle : T.boundary.get i ≤ w265349 T.boundary J := by
      rw [w303932]
      exact le_biSup T.boundary.get hi
    exact Scheme.IdealSheafData.support_antitone hle (hC.2.1 hx)

end w947660

end
