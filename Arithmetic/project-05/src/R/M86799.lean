import Mathlib
import R.M25534
import R.M86160
import R.M67315
import R.M73645
import R.M97060
import R.M17658
import R.M75363
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace w947660

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}

theorem w837775 {W Y : Scheme.{u}} (f : W ⟶ Y) {ι : Sort*} (U : ι → W.Opens)
    (hU : iSup U = ⊤) (h : ∀ i, Smooth ((U i).ι ≫ f)) : Smooth f := by
  have w514551 : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ w514551
  have w209202 : (⨆ i : PLift ι, U i.down) = ⊤ := by
    rw [← hU]
    exact le_antisymm (iSup_le fun i => le_iSup U i.down)
      (iSup_le fun i => le_iSup (fun j : PLift ι => U j.down) (PLift.up i))
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (fun i : PLift ι => U i.down) w209202).mpr
    fun i => h i.down

theorem w575961 {U V : X.Opens} (hVU : V ≤ U) (c : w624375 p U m)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : w360251 Z U = c.w230504 S) :
    w360251 Z V = (c.v243971 hVU).w230504 S := by
  have h' : Z.comap U.ι = (w774289 k m S).comap c.map := by
    rw [← w830706, h, w624375.w165618]
  rw [w830706, w624375.w165618, w624375.v720014,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

theorem w723250 {Y : Scheme.{u}} (Z : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : w360251 Z U = ⊤) : w360251 Z V = ⊤ := by
  rw [w125619 Z hVU, h, Scheme.IdealSheafData.comap_top]

theorem w586216 (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (c : w624375 p U m) (S : Finset (Fin m))
    (h : w360251 Z U = c.w230504 S) :
    Smooth ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) := by
  have w387345 : Smooth (w382548 k (m - S.card)) := w648538 ..
  have het : Etale (c.w417310 hU Z S h).map :=
    (c.w417310 hU Z S h).w790410
  have w710136 : Smooth (c.w417310 hU Z S h).map := inferInstance
  have hc : (c.w417310 hU Z S h).map ≫ w382548 k (m - S.card)
      = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) :=
    (c.w417310 hU Z S h).w876678
  rw [← hc]
  infer_instance

theorem w862970 (Z : X.IdealSheafData)
    (h : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n) (S : Finset (Fin n)),
        w360251 Z U = c.w230504 S) :
    Smooth (Z.subschemeι ≫ p) := by
  classical
  have w514551 : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ w514551
  have key : ∀ y : ↥Z.subscheme, ∃ W : (Z.subscheme).Opens,
      y ∈ W ∧ Smooth (W.ι ≫ (Z.subschemeι ≫ p)) := by
    intro y
    have hy : Z.subschemeι.base y ∈ Z.support := by
      have hmem : Z.subschemeι.base y ∈ Set.range Z.subschemeι.base := Set.mem_range_self y
      simpa using hmem
    obtain ⟨U, hxU, n, c, S, hS⟩ := h _ hy
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
    have hV' : IsAffineOpen V := hV
    refine ⟨Z.subschemeι ⁻¹ᵁ V, hxV, ?_⟩
    exact w586216 Z hV' (c.v243971 hVU) S
      (w575961 hVU c Z S hS)
  choose W w072924 w657664 using key
  have hsup : (⨆ y, W y) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, w072924 y⟩
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top W hsup).mpr w657664

theorem w283135 (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h : w537593 p Z E) : Smooth (Z.subschemeι ≫ p) := by
  unfold w537593 at h
  refine w862970 Z ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, S, -, -, -, hS⟩ := h x hx
  exact ⟨U, hxU, n, c, S, hS⟩

private theorem w023118 {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  have hreg : IsSMulRegular A r := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
  have key : ∀ x : A, algebraMap R A r * x = 0 → x = 0 := by
    intro x hx
    have w387345 : r • x = r • (0 : A) := by
      rw [smul_zero, Algebra.smul_def]
      exact hx
    exact hreg w387345
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

theorem w224341 {U : X.Opens} (hU : IsAffineOpen U) (c : w624375 p U m)
    (j : Fin m) : c.v724479 j ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) := by
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    c.w295334 hU
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    inferInstance
  have halg : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      = c.w501774 := c.w163235
  have w822548 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have w973272 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k)
      ∈ nonZeroDivisors (MvPolynomial (ULift.{u} (Fin m)) k) :=
    mem_nonZeroDivisors_of_ne_zero w822548
  have key : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      (MvPolynomial.X (ULift.up.{u} j)) ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) :=
    w023118 w973272
  rw [halg] at key
  rwa [c.w162317 j] at key

private theorem w760166 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ k)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := by
  classical
  obtain ⟨ψ, w225531, w088964, w401018⟩ : ∃ ψ : MvPolynomial σ k →+* MvPolynomial σ k,
      (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial σ k)
        (fun i : σ => if i = j then (0 : MvPolynomial σ k) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have w111379 : (MvPolynomial.X j : MvPolynomial σ k)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, w225531]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [w088964, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr w111379).symm
      · rw [w401018 i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, w088964, zero_mul]
  rw [map_mul, w401018 s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
  have w183767 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, w183767, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem w738943 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (w760166 hjs (a' - b') h)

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
  have hreg : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := by
    intro a b h
    exact hw a b (by simpa only [smul_eq_mul] using h)
  have w463721 : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have hy : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map) ((Ideal.Quotient.mk I) w) *
        (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (w463721 hy)

theorem w562000 {U : X.Opens} (hU : IsAffineOpen U) (c : w624375 p U m)
    {j s : Fin m} (hjs : j ≠ s) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.v724479 s * x ∈ Ideal.span {c.v724479 j}) : x ∈ Ideal.span {c.v724479 j} := by
  classical
  have w860493 : Ideal.map c.w501774
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      = Ideal.span {c.v724479 j} := by
    rw [Ideal.map_span, Set.image_singleton, c.w162317]
  have w844594 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) k ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => w738943 w844594 a b h
  have hx' : c.w501774 (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.w501774
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}) := by
    rw [w860493, c.w162317]
    exact hx
  have hfin := w951427 (c.w042043 hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [w860493] at hfin
  exact hfin

private theorem w600376 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) :
    ∀ (n : ℕ) (r : MvPolynomial σ k),
      (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ MvPolynomial.X s * r →
        (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ r := by
  intro n
  induction n with
  | zero =>
    intro r _
    rw [pow_zero]
    exact one_dvd r
  | succ n ih =>
    intro r hr
    have w822548 : (MvPolynomial.X j : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
    have h1 : (MvPolynomial.X j : MvPolynomial σ k) ∣ MvPolynomial.X s * r :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hr
    have h2 : (MvPolynomial.X j : MvPolynomial σ k) ∣ r :=
      Ideal.mem_span_singleton.mp
        (w760166 hjs r (Ideal.mem_span_singleton.mpr h1))
    obtain ⟨r', rfl⟩ := h2
    have h3 : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.X j ^ n ∣
        MvPolynomial.X j * (MvPolynomial.X s * r') := by
      have e1 : (MvPolynomial.X j : MvPolynomial σ k) * (MvPolynomial.X s * r')
          = MvPolynomial.X s * (MvPolynomial.X j * r') := by ring
      have e2 : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.X j ^ n
          = MvPolynomial.X j ^ (n + 1) := by ring
      rw [e1, e2]
      exact hr
    have h4 : (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ MvPolynomial.X s * r' :=
      (mul_dvd_mul_iff_left w822548).mp h3
    have h5 := ih r' h4
    have w694113 : (MvPolynomial.X j : MvPolynomial σ k) ^ (n + 1)
        = MvPolynomial.X j * MvPolynomial.X j ^ n := by ring
    rw [w694113]
    exact mul_dvd_mul_left _ h5

private theorem w421841 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (n : ℕ)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    (w600376 hjs n (a' - b') (Ideal.mem_span_singleton.mp h)))

theorem w130266 {U : X.Opens} (hU : IsAffineOpen U) (c : w624375 p U m)
    {j s : Fin m} (hjs : j ≠ s) (n : ℕ) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.v724479 s * x ∈ Ideal.span {c.v724479 j ^ n}) :
    x ∈ Ideal.span {c.v724479 j ^ n} := by
  classical
  have w860493 : Ideal.map c.w501774
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      = Ideal.span {c.v724479 j ^ n} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, c.w162317]
  have w844594 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) k ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => w421841 w844594 n a b h
  have hx' : c.w501774 (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.w501774
          (Ideal.span
            {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}) := by
    rw [w860493, c.w162317]
    exact hx
  have hfin := w951427 (c.w042043 hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [w860493] at hfin
  exact hfin

theorem w567896 {U : X.Opens} (hU : IsAffineOpen U) (c : w624375 p U m)
    {j s : Fin m} (hjs : j ≠ s) (w713276 : Ideal.span {c.v724479 j} ≠ ⊤) :
    c.v724479 s ∉ Ideal.span {c.v724479 j} := by
  intro hmem
  have hmul : c.v724479 s * 1 ∈ Ideal.span {c.v724479 j} := by
    rw [mul_one]
    exact hmem
  have h1 : (1 : ↑(X.presheaf.obj (op U))) ∈ Ideal.span {c.v724479 j} :=
    w562000 hU c hjs 1 hmul
  exact w713276 ((Ideal.eq_top_iff_one _).mpr h1)

theorem w037505 {U : X.Opens} (hU : IsAffineOpen U)
    (c : w624375 p U m) {t s : Fin m} (w082701 : t ≠ s) (y : X) (hy : y ∈ U)
    (h : Ideal.span {(X.presheaf.germ U y hy).hom (c.v724479 t)}
        = IsLocalRing.maximalIdeal (X.presheaf.stalk y)) :
    IsUnit ((X.presheaf.germ U y hy).hom (c.v724479 s)) := by
  obtain ⟨z, rfl⟩ : ∃ z : ↥U, (z : X) = y := ⟨⟨y, hy⟩, rfl⟩
  by_contra w247376
  have hlocal := hU.isLocalization_stalk z
  have halg : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
      = (X.presheaf.germ U (z : X) hy).hom := rfl
  have hmem : (X.presheaf.germ U (z : X) hy).hom (c.v724479 s)
      ∈ Ideal.span {(X.presheaf.germ U (z : X) hy).hom (c.v724479 t)} := by
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact w247376
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.surj
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) a
  have key : (X.presheaf.germ U (z : X) hy).hom
        (c.v724479 s * (u : ↑(X.presheaf.obj (op U))))
      = (X.presheaf.germ U (z : X) hy).hom (b * c.v724479 t) := by
    rw [map_mul, map_mul, ← ha, ← halg, ← hbu]
    ring
  have w267534 : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
        (c.v724479 s * (u : ↑(X.presheaf.obj (op U))))
      = (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X))) (b * c.v724479 t) := by
    rw [halg]
    exact key
  obtain ⟨v, w573381⟩ := IsLocalization.exists_of_eq
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) w267534
  have w145499 : c.v724479 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ Ideal.span {c.v724479 t} := by
    have heq : c.v724479 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
        = ((v : ↑(X.presheaf.obj (op U))) * b) * c.v724479 t := by
      calc c.v724479 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
          = (v : ↑(X.presheaf.obj (op U))) * (c.v724479 s * (u : ↑(X.presheaf.obj (op U)))) := by
            ring
        _ = (v : ↑(X.presheaf.obj (op U))) * (b * c.v724479 t) := w573381
        _ = ((v : ↑(X.presheaf.obj (op U))) * b) * c.v724479 t := by ring
    rw [heq]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  have hfin := w562000 hU c w082701
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U)))) w145499
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hfin
  have hunit : IsUnit ((X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [← halg]
      exact IsLocalization.map_units _ v
    · rw [← halg]
      exact IsLocalization.map_units _ u
  have w514182 : (X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (z : X)) := by
    rw [← h, ← hw, map_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  exact (IsLocalRing.maximalIdeal.isMaximal ↑(X.presheaf.stalk (z : X))).ne_top
    (Ideal.eq_top_of_isUnit_mem _ w514182 hunit)

theorem w155174 {U : X.Opens} (hU : IsAffineOpen U)
    (c : w624375 p U m) {j s : Fin m} (hjs : j ≠ s) :
    (Ideal.Quotient.mk (Ideal.span {c.v724479 j})) (c.v724479 s) ∈
      nonZeroDivisors (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.v724479 j}) := by
  have key : ∀ x : (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.v724479 j}),
      (Ideal.Quotient.mk (Ideal.span {c.v724479 j})) (c.v724479 s) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : c.v724479 s * y ∈ Ideal.span {c.v724479 j} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (w562000 hU c hjs y hx')
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

private theorem w855377 {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ hle = V.topIso.inv := by
  simp
  rfl

private theorem w504406 {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) := by
  rw [w855377 V hle]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem w833216 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : w360251 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have key := Scheme.IdealSheafData.w513275 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ hle
  rw [← w830706, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have w362322 : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩) = ⊤ :=
    key.symm
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact w504406 V hle
  rw [← hcomap, w362322, Ideal.comap_top]

theorem w323596 (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n),
      w360251 D U = ⊤ ∨ ∃ j : Fin n, w360251 D U = c.w230504 {j}) :
    w700544 D := by
  intro x
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  obtain ⟨V, hV, hxV, hVU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨f, hf, w090064⟩ :
      ∃ f : ↑(X.presheaf.obj (op V)), f ∈ nonZeroDivisors ↑(X.presheaf.obj (op V)) ∧
        D.ideal ⟨V, hV⟩ = Ideal.span {f} := by
    rcases hc with htop | ⟨j, hj⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [w833216 D hV (w723250 D hVU htop),
        Ideal.span_singleton_one]
    · refine ⟨(c.v243971 hVU).v724479 j, w224341 hV (c.v243971 hVU) j, ?_⟩
      rw [(c.v243971 hVU).w301477 hV D {j}
        (w575961 hVU c D {j} hj), Finset.coe_singleton,
        Set.image_singleton]
  exact ⟨⟨V, hV⟩, f, hxV, hf, w090064⟩

private theorem w762978 {Y : Scheme.{u}}
    (I : Y.IdealSheafData) {U : Y.Opens} (h : w360251 I U = ⊤) {x : Y} (hxU : x ∈ U) :
    x ∉ I.support := by
  intro hx
  have h1 : (⟨x, hxU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hx
  rw [← w830706, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨x, hxU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

theorem w426211 (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n),
      w360251 D U = ⊤ ∨ ∃ j : Fin n, w360251 D U = c.w230504 {j}) :
    w208929 p D := by
  rw [w887372]
  refine ⟨w323596 D h, w862970 D ?_⟩
  intro x hx
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  rcases hc with hc | ⟨j, hj⟩
  · exact absurd hx (w762978 D hc hxU)
  · exact ⟨U, hxU, n, c, {j}, hj⟩

end w947660
