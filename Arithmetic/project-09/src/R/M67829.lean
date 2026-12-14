import Mathlib
import R.M61815
import R.M26590
import R.M29553
import R.M80962
import R.M14553

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

private theorem w519275 {X : Scheme.{u}} (V : X.affineOpens)
    (q : PrimeSpectrum Γ(X, V.1)) :
    ∃ (y : ↥X) (hy : y ∈ V.1), V.2.primeIdealOf ⟨y, hy⟩ = q := by
  have hV : IsAffineOpen V.1 := V.2
  have hyV : hV.fromSpec.base q ∈ V.1 := by
    have hmem : hV.fromSpec.base q ∈ Set.range (hV.fromSpec.base) := Set.mem_range_self q
    rw [hV.range_fromSpec] at hmem
    exact hmem
  refine ⟨_, hyV, ?_⟩
  exact hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hyV⟩)

theorem w752196 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (V : X.affineOpens) (h : ∀ y : ↥X, y ∈ V.1 → y ∉ Z.support) :
    Z.ideal V = ⊤ := by
  by_contra w713276
  obtain ⟨m, hm, w812727⟩ := Ideal.exists_le_maximal (Z.ideal V) w713276
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨y, hyV, w521305⟩ := w519275 V ⟨m, hmp⟩
  let _ : Algebra Γ(X, V.1) (X.presheaf.stalk y) :=
    (X.presheaf.germ V.1 y hyV).hom.toAlgebra
  have w980083 := V.2.isLocalization_stalk (⟨y, hyV⟩ : V.1)
  rw [w521305] at w980083
  have hloc : IsLocalization m.primeCompl (X.presheaf.stalk y) := w980083
  refine h _ hyV ?_
  rw [w049242, w259104 Z y V hyV]
  refine le_trans (Ideal.map_mono w812727) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ m f).mp hu hf

private theorem w235595 {X : Scheme.{u}}
    (I : X.IdealSheafData) (y : ↥X) (hy : y ∉ I.support) :
    ∃ V : X.affineOpens, y ∈ V.1 ∧ I.ideal V = ⊤ := by
  obtain ⟨U, hyU, -⟩ :=
    Scheme.w419453 (X := X) (x := y) (U := ⊤) trivial
  have hny := hy
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hyU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff] at hny
  push Not at hny
  obtain ⟨s, hs, w336925⟩ := hny
  refine ⟨X.affineBasicOpen s, w336925, ?_⟩
  let _ : Algebra Γ(X, U.1) Γ(X, X.basicOpen s) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have hloc : IsLocalization.Away s Γ(X, X.basicOpen s) := U.2.isLocalization_basicOpen s
  have hunit : IsUnit (algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(X, X.basicOpen s)
      ⟨s, Submonoid.mem_powers s⟩
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s ∈ I.ideal (X.affineBasicOpen s) := by
    rw [← I.map_ideal_basicOpen U s]
    exact Ideal.mem_map_of_mem _ hs
  exact Ideal.eq_top_of_isUnit_mem _ hmem hunit

theorem w487060 {X : Scheme.{u}}
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (w472461 : ∀ x : ↥X, w900427 I x ≤ (m : ℕ∞)) {x : ↥X} (hx : x ∈ Z.support) :
    x ∉ I₀.support := by
  intro hx0
  have w512847 : w787969 Z x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (w049242 Z x).mp hx
  have hI0 : w787969 I₀ x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (w049242 I₀ x).mp hx0
  have w525960 : w787969 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (m + 1) := by
    rw [hfac, w826513, w519673, pow_succ]
    exact Ideal.mul_mono (Ideal.pow_right_mono w512847 m) hI0
  have h1 := (w159193 I x (m + 1)).mpr w525960
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans h1 (w472461 x)
  have h4 : m + 1 ≤ m := by exact_mod_cast h3
  omega

theorem w842809 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (w472461 : ∀ x : ↥X, w900427 I x ≤ (m : ℕ∞)) (w766263 : w308203 k p I m) :
    w308203 k p I₀ m := by
  refine (w107791 k p I₀ m).mpr ?_
  intro i hi
  refine w868422 ?_
  intro y
  by_cases w687878 : y ∈ Z.support
  · obtain ⟨V, hyV, hV⟩ := w235595 I₀ y
      (w487060 Z I I₀ m hfac w472461 w687878)
    refine ⟨V, hyV, ?_⟩
    have htop : (I₀ ^ (m - i)).ideal V = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show I₀.ideal V ^ (m - i) = ⊤
      rw [hV, ← Ideal.one_eq_top, one_pow]
    rw [htop]
    exact le_top
  · obtain ⟨V, hyV, hV⟩ := w235595 Z y w687878
    refine ⟨V, hyV, ?_⟩
    have w623020 : I.ideal V = I₀.ideal V := by
      rw [hfac, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show Z.ideal V ^ m * I₀.ideal V = I₀.ideal V
      rw [hV, ← Ideal.one_eq_top, one_pow, one_mul]
    have w197245 : (w636749 k p i I).ideal V
        = (w636749 k p i I₀).ideal V := by
      rw [w573642, w573642, w623020]
    have hb : ((w636749 k p i I).ideal V) ^ m ≤ (I.ideal V) ^ (m - i) := by
      have w055743 := Scheme.IdealSheafData.le_def.mp ((w107791 k p I m).mp w766263 i hi) V
      rwa [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow] at w055743
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    show ((w636749 k p i I₀).ideal V) ^ m ≤ (I₀.ideal V) ^ (m - i)
    rw [← w623020, ← w197245]
    exact hb

end w947660
