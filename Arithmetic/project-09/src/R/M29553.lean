import Mathlib
import R.M13793
import R.M62299

namespace w947660

open AlgebraicGeometry TopologicalSpace

universe u

variable {X : Scheme.{u}}

noncomputable def w787969 (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)

private theorem w585242 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (W W' : X.affineOpens) (h : W = W') (hW : x ∈ W.1) (hW' : x ∈ W'.1) :
    Ideal.map (X.presheaf.germ W.1 x hW).hom (I.ideal W)
      = Ideal.map (X.presheaf.germ W'.1 x hW').hom (I.ideal W') := by
  subst h
  rfl

open CategoryTheory in
private theorem w502847 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (f : Γ(X, U.1)) (hxU : x ∈ U.1)
    (hxf : x ∈ (X.affineBasicOpen f).1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U)
      = Ideal.map (X.presheaf.germ (X.affineBasicOpen f).1 x hxf).hom
          (I.ideal (X.affineBasicOpen f)) := by
  have hxf' : x ∈ X.basicOpen f := hxf
  have w732136 : (X.presheaf.germ (X.basicOpen f) x hxf').hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      = (X.presheaf.germ U.1 x hxU).hom := by
    rw [← CommRingCat.hom_comp, X.presheaf.germ_res]
  have h1 : Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom
      (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U))
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
    rw [Ideal.map_map, w732136]
  rw [← h1]
  exact congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom J) (I.map_ideal_basicOpen U f)

private theorem w058599 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (V U : X.affineOpens) (hxV : x ∈ V.1) (hxU : x ∈ U.1) :
    Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V)
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
  obtain ⟨f, g, hfg, hxf⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hxV, hxU⟩
  have hxg : x ∈ X.basicOpen g := by rw [← hfg]; exact hxf
  have hW : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
  rw [w502847 I x V f hxV hxf,
    w502847 I x U g hxU hxg]
  exact w585242 I x (X.affineBasicOpen f) (X.affineBasicOpen g) hW hxf hxg

theorem w259104 (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) :
    w787969 I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  have h : w787969 I x = ⨆ V : {V : X.affineOpens // x ∈ V.1.1},
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1) := rfl
  rw [h]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨V, hxV⟩
    exact le_of_eq (w058599 I x V U hxV hx)
  · exact le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩

theorem w733985 (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hx : x ∈ U.1)
    {s : Γ(X, U.1)} (hs : s ∈ I.ideal U) :
    (X.presheaf.germ U.1 x hx).hom s ∈ w787969 I x := by
  have h : Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) ≤ w787969 I x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩
  exact SetLike.le_def.mp h (Ideal.mem_map_of_mem _ hs)

theorem w708317 (x : X) : w787969 (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨U, hxU⟩ := X.w441420 x
  have h1 : (1 : Γ(X, U.1)) ∈ (⊤ : X.IdealSheafData).ideal U := by simp
  have h3 : Ideal.map (X.presheaf.germ U.1 x hxU).hom ((⊤ : X.IdealSheafData).ideal U) ≤
      w787969 (⊤ : X.IdealSheafData) x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom ((⊤ : X.IdealSheafData).ideal V.1)) ⟨U, hxU⟩
  have h2 := Ideal.mem_map_of_mem (X.presheaf.germ U.1 x hxU).hom h1
  rw [map_one] at h2
  exact (Ideal.eq_top_iff_one _).mpr (SetLike.le_def.mp h3 h2)

theorem w785511 (x : X) : w787969 (⊥ : X.IdealSheafData) x = ⊥ := by
  have h : ∀ U : X.affineOpens, (⊥ : X.IdealSheafData).ideal U = ⊥ := fun U => by simp
  simp only [w787969, h, Ideal.map_bot, iSup_bot]

theorem w249284 {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    w787969 I x ≤ w787969 J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)) ≤
      ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1)
  exact iSup_mono fun U => Ideal.map_mono (h U.1)

private theorem w066245 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : {U : X.affineOpens // x ∈ U.1.1}) :
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1) ≤ w787969 I x :=
  le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
    Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) U

private theorem w715364 {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    w787969 (I ⊔ J) x ≤ w787969 I x ⊔ w787969 J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
      Ideal.map (X.presheaf.germ U.1.1 x U.2).hom ((I ⊔ J).ideal U.1)) ≤
      w787969 I x ⊔ w787969 J x
  refine iSup_le fun U => ?_
  have h1 : (I ⊔ J).ideal U.1 = I.ideal U.1 ⊔ J.ideal U.1 := rfl
  rw [h1, Ideal.map_sup]
  exact sup_le (le_sup_of_le_left (w066245 I x U))
    (le_sup_of_le_right (w066245 J x U))

theorem w862858 (I J : X.IdealSheafData) (x : X) :
    w787969 (I ⊔ J) x = w787969 I x ⊔ w787969 J x :=
  le_antisymm (w715364 I J x)
    (sup_le (w249284 le_sup_left x) (w249284 le_sup_right x))

theorem w826513 (I J : X.IdealSheafData) (x : X) :
    w787969 (I * J) x = w787969 I x * w787969 J x := by
  obtain ⟨U, hxU⟩ := X.w441420 x
  have hmul : (I * J).ideal U = I.ideal U * J.ideal U :=
    congrFun (Scheme.IdealSheafData.ideal_mul ..) U
  rw [w259104 (I * J) x U hxU, w259104 I x U hxU,
    w259104 J x U hxU, hmul, Ideal.map_mul]

private theorem w140523 {X : Scheme.{u}} :
    (1 : X.IdealSheafData) = ⊤ := rfl

theorem w519673 (I : X.IdealSheafData) (n : ℕ) (x : X) :
    w787969 (I ^ n) x = w787969 I x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, w140523, w708317, Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, pow_succ, w826513, ih]

private theorem w684228 {X : Scheme.{u}} (x : X) (U : X.Opens) (hxU : x ∈ U)
    (f : Γ(X, U)) :
    (X.presheaf.germ U x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      x ∉ X.basicOpen f := by
  have h := AlgebraicGeometry.Scheme.mem_basicOpen X f x hxU
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hn hx
    exact hn (h.mp hx)
  · intro hn hu
    exact hn (h.mpr hu)

private theorem w834532 {X : Scheme.{u}}
    (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hxU : x ∈ U.1) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal U,
      (X.presheaf.germ U.1 x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hxU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    exact (w684228 x U.1 hxU f).mpr (h f hf)
  · intro h f hf
    exact (w684228 x U.1 hxU f).mp (h f hf)

theorem w049242 (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ w787969 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨U, w772404⟩ := X.w441420 x
  have hxU : x ∈ U.1 := w772404
  rw [w259104 I x U hxU, Ideal.map_le_iff_le_comap,
    w834532 I x U hxU]
  constructor
  · intro h f hf
    exact h f hf
  · intro h f hf
    exact h hf

theorem w784718 (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ w787969 I x ≠ ⊤ := by
  rw [w049242]
  refine ⟨fun h htop => ?_, fun h => IsLocalRing.le_maximalIdeal h⟩
  rw [htop, top_le_iff] at h
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top h

noncomputable def w900427 (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  w770989 (w787969 I x)

theorem w119595 (I : X.IdealSheafData) (x : X) :
    w900427 I x = w770989 (w787969 I x) := rfl

theorem w159193 (I : X.IdealSheafData) (x : X) (n : ℕ) :
    (n : ℕ∞) ≤ w900427 I x ↔
      w787969 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n :=
  w620079 (w787969 I x) n

theorem w915864 (x : X) : w900427 (⊤ : X.IdealSheafData) x = 0 := by
  rw [w119595, w708317, w358977]

theorem w191089 (x : X) : w900427 (⊥ : X.IdealSheafData) x = ⊤ := by
  rw [w119595, w785511, w501521]

theorem w599721 {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    w900427 J x ≤ w900427 I x :=
  w094938 (w249284 h x)

theorem w852962 (I J : X.IdealSheafData) (x : X) :
    w900427 (I ⊔ J) x = min (w900427 I x) (w900427 J x) := by
  rw [w119595, w862858, w542774]
  rfl

theorem w926251 (I J : X.IdealSheafData) (x : X) :
    w900427 I x + w900427 J x ≤ w900427 (I * J) x := by
  rw [w119595 (I * J), w826513]
  exact w639834 (w787969 I x) (w787969 J x)

theorem w533106 (I : X.IdealSheafData) (c : ℕ) (x : X) :
    (c : ℕ∞) * w900427 I x ≤ w900427 (I ^ c) x := by
  rw [w119595 (I ^ c), w519673]
  exact w834417 (w787969 I x) c

theorem w723165 (I : X.IdealSheafData) (x : X) :
    1 ≤ w900427 I x ↔ x ∈ I.support := by
  rw [w119595, w452168, w049242]

theorem w392610 (I : X.IdealSheafData) (x : X) :
    w900427 I x = 0 ↔ x ∉ I.support := by
  rw [w119595, w350524,
    w049242]

theorem w412157 [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (x : X) (h : w787969 I x ≠ ⊥) : w900427 I x ≠ ⊤ := by
  obtain ⟨U, hxU⟩ := X.w441420 x
  have w181987 : x ∈ U.1 := hxU
  have w298583 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let w930230 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x w181987).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, w181987⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, w181987⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, w181987⟩).asIdeal.primeCompl _ w298583
  rw [w119595]
  exact w982853 h

theorem w521715 [IsLocallyNoetherian X] (I : X.IdealSheafData) (x : X) :
    w900427 I x = ⊤ ↔ w787969 I x = ⊥ := by
  constructor
  · intro h
    by_contra w713276
    exact w412157 I x w713276 h
  · intro h
    rw [w119595, h, w501521]

theorem w653286 {I J : X.IdealSheafData} {x : X}
    (h : w787969 I x = w787969 J x) : w900427 I x = w900427 J x := by
  rw [w119595, w119595, h]

theorem w355760 (I : X.IdealSheafData) (x : X) :
    w900427 I x = 1 ↔
      w787969 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
        ¬ w787969 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  constructor
  · intro h
    constructor
    · have ha : ((1 : ℕ) : ℕ∞) ≤ w900427 I x := by rw [h]; simp
      simpa using (w159193 I x 1).mp ha
    · intro hle
      have h2 := (w159193 I x 2).mpr hle
      rw [h] at h2
      have h3 : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
      omega
  · rintro ⟨ha, hb⟩
    have ha' : ((1 : ℕ) : ℕ∞) ≤ w900427 I x := (w159193 I x 1).mpr (by simpa using ha)
    have hb' : ¬ ((2 : ℕ) : ℕ∞) ≤ w900427 I x := fun hc => hb ((w159193 I x 2).mp hc)
    rcases eq_or_ne (w900427 I x) ⊤ with htop | hfin
    · exact absurd (htop ▸ le_top) hb'
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hn] at ha' hb' ⊢
      have hn1 : 1 ≤ n := by exact_mod_cast ha'
      have hn2 : ¬ (2 ≤ n) := fun hc => hb' (by exact_mod_cast hc)
      have hn3 : n = 1 := by omega
      rw [hn3, Nat.cast_one]

private theorem w781712 {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ¬ IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R ^ 2 := by
  intro hle
  refine h (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal R) (IsNoetherian.noetherian _) ?_ ?_)
  · rw [Ideal.smul_eq_mul, ← pow_two]
    exact hle
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge

theorem w564784 [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (x : X)
    (h : w787969 I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (w713276 : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥) :
    w900427 I x = 1 := by
  obtain ⟨U, hxU⟩ := X.w441420 x
  have w181987 : x ∈ U.1 := hxU
  have w298583 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let w930230 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x w181987).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, w181987⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, w181987⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, w181987⟩).asIdeal.primeCompl _ w298583
  rw [w355760]
  refine ⟨h.le, ?_⟩
  rw [h]
  exact w781712 w713276

private theorem w418283 {R : Type*} [CommRing R]
    (W : Set (PrimeSpectrum R)) (hW : IsClosed W) (q : PrimeSpectrum R)
    (h : PrimeSpectrum.vanishingIdeal W ≤ q.asIdeal) : q ∈ W := by
  have h0 : q ∈ PrimeSpectrum.zeroLocus
      ((PrimeSpectrum.vanishingIdeal W : Ideal R) : Set R) :=
    (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun y hy => h hy)
  rwa [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hW.closure_eq] at h0

private theorem v100892 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing S] (p : Ideal R) [p.IsPrime] [IsLocalization p.primeCompl S]
    (J : Ideal R) (w513829 : J.IsRadical) (w271607 : J ≤ p)
    (w159613 : ∀ q : Ideal R, q.IsPrime → J ≤ q → q ≤ p → q = p) :
    Ideal.map (algebraMap R S) J = IsLocalRing.maximalIdeal S := by
  have w428092 : Ideal.map (algebraMap R S) p = IsLocalRing.maximalIdeal S :=
    IsLocalization.AtPrime.map_eq_maximalIdeal ..
  have w246673 : Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≤ p := by
    intro r hr
    by_contra hrp
    rw [Ideal.mem_comap] at hr
    have w587241 : r ∈ p.primeCompl := hrp
    have hunit : IsUnit (algebraMap R S r) := IsLocalization.map_units S ⟨r, w587241⟩
    have w247376 := (IsLocalRing.mem_maximalIdeal _).mp hr
    rw [mem_nonunits_iff] at w247376
    exact w247376 hunit
  refine le_antisymm (le_trans (Ideal.map_mono w271607) (le_of_eq w428092)) ?_
  have hle : IsLocalRing.maximalIdeal S ≤ (Ideal.map (algebraMap R S) J).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨w704251, hPprime⟩
    have : P.IsPrime := hPprime
    have w044968 : P ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hPprime.ne_top
    have h1 : Ideal.comap (algebraMap R S) P = p := by
      refine w159613 _ (Ideal.comap_isPrime (algebraMap R S) P) ?_ ?_
      · rw [← Ideal.map_le_iff_le_comap]
        exact w704251
      · exact le_trans (Ideal.comap_mono w044968) w246673
    have heq : IsLocalRing.maximalIdeal S = P := by
      rw [← w428092, ← h1]
      exact IsLocalization.map_under p.primeCompl S P
    exact heq.le
  refine hle.trans ?_
  rw [← IsLocalization.map_radical p.primeCompl S J]
  exact Ideal.map_mono w513829

theorem w899700 (Z : TopologicalSpace.Closeds X) (ξ : X)
    (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T) :
    w787969 (Scheme.IdealSheafData.vanishingIdeal Z) ξ
      = IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) := by
  obtain ⟨U, w772404⟩ := X.w441420 ξ
  have hxU : ξ ∈ U.1 := w772404
  have hU : IsAffineOpen U.1 := U.2
  have w407894 : IsClosed (Z : Set X) := Z.2
  have hcont : Continuous (⇑(hU.fromSpec)) := (hU.fromSpec).continuous
  have w514293 : ξ ∈ T := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have w348388 : ξ ∈ (Z : Set X) := hT.1.2 w514293
  have w337674 : IsClosed ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
    w407894.preimage hcont
  have w094489 : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
      = PrimeSpectrum.vanishingIdeal (⇑hU.fromSpec ⁻¹' (Z : Set X)) := rfl
  have hfp : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) = ξ :=
    hU.fromSpec_primeIdealOf ⟨ξ, hxU⟩
  have w413239 : hU.primeIdealOf ⟨ξ, hxU⟩ ∈ (⇑(hU.fromSpec) ⁻¹' (Z : Set X)) := by
    show (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ∈ (Z : Set X)
    rw [hfp]
    exact w348388
  rw [w259104 _ ξ U hxU, w094489]
  let w930230 : Algebra Γ(X, U.1) (X.presheaf.stalk ξ) :=
    (X.presheaf.germ U.1 ξ hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk ξ) := hU.isLocalization_stalk ⟨ξ, hxU⟩
  have halg : (X.presheaf.germ U.1 ξ hxU).hom
      = algebraMap Γ(X, U.1) (X.presheaf.stalk ξ) := rfl
  rw [halg]
  refine v100892 (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal _
    (PrimeSpectrum.isRadical_vanishingIdeal _) ?_ ?_
  · intro f hf
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ w413239
  · intro q hq w941490 hqp
    have hQW : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈
        ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
      w418283 _ w337674 ⟨q, hq⟩ w941490
    have hQP : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ hU.primeIdealOf ⟨ξ, hxU⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact fun y hy => hqp hy
    have w153952 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ ξ := by
      have w912313 := hQP.map hcont
      rwa [hfp] at w912313
    have w023101 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ (Z : Set X) := hQW
    have hirr : IsIrreducible
        (closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))}) :=
      isIrreducible_singleton.closure
    have w647740 : closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} ⊆ (Z : Set X) :=
      w407894.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr w023101)
    have w894881 : T ⊆ closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} := by
      rw [← hξ]
      exact closure_minimal
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp w153952)) isClosed_closure
    have hmax := hT.2 ⟨hirr, w647740⟩ w894881
    have w650175 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ T :=
      hmax (subset_closure (Set.mem_singleton _))
    have w995904 : ξ ⤳ (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      specializes_iff_mem_closure.mpr (by rw [hξ]; exact w650175)
    have hind : Topology.IsInducing (⇑(hU.fromSpec)) :=
      (hU.fromSpec).isOpenEmbedding.toIsEmbedding.toIsInducing
    have h3 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ⤳
        (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) := by
      rw [hfp]
      exact w995904
    have hPQ : hU.primeIdealOf ⟨ξ, hxU⟩ ⤳ (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      hind.specializes_iff.mp h3
    have hpq : (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal ≤ q := by
      have h2 := specializes_iff_mem_closure.mp hPQ
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at h2
      exact fun y hy => h2 hy
    exact le_antisymm hqp hpq

theorem w398750 [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X)
    (ξ : X) (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (w713276 : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ≠ ⊥) :
    w900427 (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  w564784 _ ξ
    (w899700 Z ξ T hT hξ) w713276

private theorem w158162 {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ¬ IsField R) : IsLocalRing.maximalIdeal R ≠ ⊥ :=
  fun hb => h (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hb)

theorem w966410 [IsLocallyNoetherian X]
    (Z : TopologicalSpace.Closeds X) (ξ : X) (T : Set X)
    (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (w291879 : ¬ IsField (X.presheaf.stalk ξ)) :
    w900427 (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  w398750 Z ξ T hT hξ (w158162 w291879)

private theorem w581882 {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) :
    Ideal.map f (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal S := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hx
    have h2 := hu.map g
    rwa [hgf] at h2
  · intro z hz
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
    have w101753 : g z ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply hz
      have h2 := hu.map f
      rwa [hfg] at h2
    have h3 : f (g z) ∈ Ideal.map f (IsLocalRing.maximalIdeal R) := Ideal.mem_map_of_mem _ w101753
    rwa [hfg] at h3

private theorem w918976 {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (J : Ideal R) :
    w770989 (Ideal.map f J) = w770989 J := by
  have hf := w581882 f g hgf hfg
  have hg := w581882 g f hfg hgf
  have h1 : w770989 J ≤ w770989 (Ideal.map f J) :=
    w695341 f hf.le J
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have h2 : Ideal.map g (Ideal.map f J) = J := by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  have h3 : w770989 (Ideal.map f J) ≤ w770989 (Ideal.map g (Ideal.map f J)) :=
    w695341 g hg.le (Ideal.map f J)
  rw [h2] at h3
  exact le_antisymm h3 h1

open CategoryTheory in
private theorem w794555 {A B C : CommRingCat} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (x : A) : g.hom (f.hom x) = k.hom x := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

open CategoryTheory in
theorem w602465 {Y : Scheme.{u}} (h : Y ⟶ X) [IsOpenImmersion h]
    (I : X.IdealSheafData) (y : Y) :
    w900427 (I.comap h) y = w900427 I (h.base y) := by
  obtain ⟨U, w521745⟩ := Y.w441420 y
  have hyU : y ∈ U.1 := w521745
  have w440107 : IsAffineOpen (h ''ᵁ U.1) := U.2.image_of_isOpenImmersion h
  have hxV : h.base y ∈ (h ''ᵁ U.1) := ⟨y, hyU, rfl⟩
  let w600373 : Γ(X, h ''ᵁ U.1) ≃+* Γ(Y, U.1) := (h.appIso U.1).commRingCatIsoToRingEquiv
  have w759487 : (I.comap h).ideal U
      = Ideal.map ((h.appIso U.1).hom).hom (I.ideal ⟨h ''ᵁ U.1, w440107⟩) := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I h U]
    exact Ideal.comap_symm w600373 ..
  have key : (h.appIso U.1).inv ≫
        (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)
      = Y.presheaf.germ U.1 y hyU := by
    rw [← Category.assoc, Scheme.Hom.appIso_inv_app]
    exact Y.presheaf.germ_res _ y hxV
  have w915468 : (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
      = X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV ≫ h.stalkMap y := by
    calc (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
        = (h.appIso U.1).hom ≫ ((h.appIso U.1).inv ≫
            (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)) := by rw [key]
      _ = h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV ≫ h.stalkMap y :=
          (Scheme.Hom.germ_stalkMap h (h ''ᵁ U.1) y hxV).symm
  have hcomp : (Y.presheaf.germ U.1 y hyU).hom.comp ((h.appIso U.1).hom).hom
      = ((h.stalkMap y).hom).comp (X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV).hom := by
    have h4 := congrArg CommRingCat.Hom.hom w915468
    rwa [CommRingCat.hom_comp, CommRingCat.hom_comp] at h4
  have w188670 : ∀ x, ((inv (h.stalkMap y)).hom) ((h.stalkMap y).hom x) = x := fun x => by
    rw [w794555 _ _ _ (IsIso.hom_inv_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  have w260953 : ∀ x, ((h.stalkMap y).hom) ((inv (h.stalkMap y)).hom x) = x := fun x => by
    rw [w794555 _ _ _ (IsIso.inv_hom_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  rw [w119595, w119595,
    w259104 (I.comap h) y U hyU,
    w259104 I (h.base y) ⟨h ''ᵁ U.1, w440107⟩ hxV, w759487, Ideal.map_map, hcomp,
    ← Ideal.map_map]
  exact w918976 (h.stalkMap y).hom (inv (h.stalkMap y)).hom w188670 w260953 _

open CategoryTheory in
theorem w962299 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (J : B.IdealSheafData)
    (x : ↥A) : w900427 (J.comap f) x = w900427 J (f.base x) :=
  w602465 f J x

noncomputable def w185976 (I : X.IdealSheafData) (m : ℕ) : Set X :=
  {x : X | (m : ℕ∞) ≤ w900427 I x}

theorem w995370 (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∈ w185976 I m ↔ (m : ℕ∞) ≤ w900427 I x := Iff.rfl

theorem w242306 (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    x ∈ w185976 I m ↔
      w787969 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ m := by
  rw [w995370, w159193]

theorem w846722 (I : X.IdealSheafData) : w185976 I 0 = Set.univ := by
  ext x
  simp [w995370]

theorem w344998 (I : X.IdealSheafData) (x : X) :
    x ∈ w185976 I 1 ↔ x ∈ I.support := by
  rw [w995370, Nat.cast_one, w723165]

theorem w963733 (I : X.IdealSheafData) : w185976 I 1 = {x : X | x ∈ I.support} := by
  ext x
  exact w344998 I x

theorem w891125 (m : ℕ) (hm : 1 ≤ m) :
    w185976 (⊤ : X.IdealSheafData) m = ∅ := by
  ext x
  simp only [w995370, Set.mem_empty_iff_false, iff_false, not_le, w915864]
  have h : 0 < m := hm
  exact_mod_cast h

theorem w178857 (I : X.IdealSheafData) {m m' : ℕ} (h : m ≤ m') :
    w185976 I m' ⊆ w185976 I m := by
  intro x hx
  rw [w995370] at hx ⊢
  refine le_trans ?_ hx
  exact_mod_cast h

theorem w375977 {I J : X.IdealSheafData} (h : I ≤ J) (m : ℕ) :
    w185976 J m ⊆ w185976 I m := by
  intro x hx
  rw [w995370] at hx ⊢
  exact le_trans hx (w599721 h x)

theorem w506995 (I J : X.IdealSheafData) (m m' : ℕ) :
    w185976 I m ∩ w185976 J m' ⊆ w185976 (I * J) (m + m') := by
  rintro x ⟨hx, hx'⟩
  rw [w995370] at hx hx' ⊢
  calc ((m + m' : ℕ) : ℕ∞) = (m : ℕ∞) + (m' : ℕ∞) := by push_cast; ring
    _ ≤ w900427 I x + w900427 J x := add_le_add hx hx'
    _ ≤ w900427 (I * J) x := w926251 I                   J x

theorem w452431 (I : X.IdealSheafData) (c m : ℕ) :
    w185976 I m ⊆ w185976 (I ^ c) (c * m) := by
  intro x hx
  rw [w995370] at hx ⊢
  calc ((c * m : ℕ) : ℕ∞) = (c : ℕ∞) * (m : ℕ∞) := by push_cast; ring
    _ ≤ (c : ℕ∞) * w900427 I x := by gcongr
    _ ≤ w900427 (I ^ c) x := w533106                   I c x

end w947660
