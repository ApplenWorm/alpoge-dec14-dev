import Mathlib
import R.M17303
import R.M66304
import R.M53536
import R.M28711
import R.M30696
import R.M40120
import R.M09965
import R.M68617
import R.M86799
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M97060
import R.M97966
import R.M58578
import R.M26590
import R.M95754
import R.M29073
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

private theorem w453025 {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) :
    X.presheaf.map f = X.presheaf.map g := by
  have h : f = g := Quiver.Hom.unop_inj (Subsingleton.elim f.unop g.unop)
  rw [h]

private theorem w560494 {X : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C D : (X.Opens)ᵒᵖ} (f : R ⟶ X.presheaf.obj A)
    (g : A ⟶ B) (g' : B ⟶ D) (e : A ⟶ C) (e' : C ⟶ D) :
    (f ≫ X.presheaf.map g) ≫ X.presheaf.map g' = f ≫ X.presheaf.map e ≫ X.presheaf.map e' := by
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, w453025 (g ≫ g') (e ≫ e')]

private theorem w180973 {Y : Scheme.{u}} {A B C D : Y.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

private theorem w733463 {Y : Scheme.{u}} (A B : Y.IdealSheafData) :
    A * B ≤ A := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem w975241 {Y : Scheme.{u}} (A : Y.IdealSheafData) {i j : ℕ}
    (h : j ≤ i) : A ^ i ≤ A ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  calc A ^ (j + d) = A ^ j * A ^ d := by rw [pow_add]
    _ ≤ A ^ j := w733463                  _ _

private theorem w959446 {Y : Scheme.{u}} (V : Y.Opens)
    (e : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (V.ι.appLE V ⊤ e).hom := by
  have h : V.ι.appLE V ⊤ e = V.topIso.inv := by
    simp
    exact w453025 _ _
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

private theorem w878058 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (V : Y.affineOpens) (h : A.comap (V : Y.Opens).ι = B.comap (V : Y.Opens).ι) :
    A.ideal V = B.ideal V := by
  have : IsAffine (V : Y.Opens).toScheme := V.2
  have e : (⊤ : (V : Y.Opens).toScheme.Opens) ≤ (V : Y.Opens).ι ⁻¹ᵁ (V : Y.Opens) := by simp
  have h1 := A.w513275 (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  have h2 := B.w513275 (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h, h2] at h1
  have hbij := w959446 (V : Y.Opens) e
  have hbot : Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom
      (⊥ : Ideal Γ((V : Y.Opens).toScheme, ⊤)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
  have h3 := congrArg (Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom) h1
  rw [Ideal.comap_map_of_surjective _ hbij.2, Ideal.comap_map_of_surjective _ hbij.2, hbot,
    sup_bot_eq, sup_bot_eq] at h3
  exact h3.symm

private theorem w964832 {X : Scheme.{u}} (x : ↥X) (W : X.Opens)
    (hx : x ∈ W) : ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨U, hU, hxU, hUW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨U, hU⟩, hxU, hUW⟩

private theorem w770907 {Y : Scheme.{u}} (U : Y.affineOpens)
    (f : Γ(Y, U.1)) (J : Ideal Γ(Y, U.1)) (x : Γ(Y, U.1))
    (hx : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
      J.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom) :
    ∃ n : ℕ, f ^ n * x ∈ J := by
  have := U.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen f)) =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hx
  obtain ⟨⟨⟨y, hy⟩, ⟨m, hm⟩⟩, hxy⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hx
  simp only at hxy
  rw [← map_mul] at hxy
  obtain ⟨⟨c, hc⟩, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hxy
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hc
  refine ⟨b + a, ?_⟩
  simp only at hcc
  have h2 : f ^ (b + a) * x = f ^ b * y := by rw [← hcc]; ring
  rw [h2]
  exact J.mul_mem_left _ hy

theorem w868422 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ y : ↥Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧ A.ideal U ≤ B.ideal U) :
    A ≤ B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine of_affine_open_cover (P := fun W : Y.affineOpens => A.ideal W ≤ B.ideal W)
    (fun y : ↥Y => (h y).choose) ?_ U ?_ ?_ ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (h y).choose_spec.1⟩
  · intro W f hW
    rw [← A.map_ideal_basicOpen W f, ← B.map_ideal_basicOpen W f]
    exact Ideal.map_mono hW
  · intro W s w477261 hs x hxA
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (B.ideal W) (s : Set Γ(Y, W.1)) w477261 x ?_
    rintro ⟨f, hf⟩
    have hmem : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
        (B.ideal W).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := by
      rw [B.map_ideal_basicOpen W f]
      refine hs ⟨f, Finset.mem_coe.mp hf⟩ ?_
      rw [← A.map_ideal_basicOpen W f]
      exact Ideal.mem_map_of_mem _ hxA
    obtain ⟨n, hn⟩ := w770907 W f (B.ideal W) x hmem
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
  · intro y
    exact (h y).choose_spec.2

theorem w501601 (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (n : ℕ) :
    w589244 k q (F ^ (n + 1) * J) ≤ F ^ n * w589244 k q J := by
  refine le_trans (w031156 k q (F ^ (n + 1)) J) (sup_le ?_ ?_)
  · exact w180973 (w975241 F (Nat.le_succ n)) le_rfl
  · calc J * w589244 k q (F ^ (n + 1))
        ≤ J * (F ^ n * w589244 k q F) :=
          w180973 le_rfl (w537182 k q F n)
      _ = F ^ n * (J * w589244 k q F) := mul_left_comm _ _ _
      _ ≤ F ^ n * w589244 k q J :=
          w180973 le_rfl
            (le_trans (w733463 J (w589244 k q F))
              (w932152 k q J))

theorem w791616 (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (m j : ℕ) (hj : j ≤ m) :
    w636749 k q j (F ^ m * J) ≤ F ^ (m - j) * w636749 k q j J := by
  revert hj
  induction j with
  | zero =>
    intro _
    rw [w022924, w022924, Nat.sub_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have h1 : m - j = (m - (j + 1)) + 1 := by omega
    rw [w354027, w354027]
    refine le_trans (w629314 k q (ih hj')) ?_
    rw [h1]
    exact w501601 k q F (w636749 k q j J) (m - (j + 1))

private theorem w427342 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (q q' : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    [LocallyOfFiniteType q'] (hq : q = q') (r : ℕ) (I : X.IdealSheafData) :
    w636749 k q r I = w636749 k q' r I := by
  subst hq
  rfl

theorem w945058 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ W)
    (j : ℕ) (I : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((w636749 k p j I).comap π).ideal V =
        (w636749 k (π ≫ p) j (I.comap π)).ideal V := by
  obtain ⟨V, hxV, hVW⟩ := w964832 x (π ⁻¹ᵁ W) hx
  refine ⟨V, hxV, hVW, ?_⟩
  have hfac : (V : X₁.Opens).ι ≫ π
      = X₁.homOfLE hVW ≫ (AlgebraicGeometry.morphismRestrict π W ≫ W.ι) := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have : IsOpenImmersion ((V : X₁.Opens).ι ≫ π) := by rw [hfac]; infer_instance
  have : AlgebraicGeometry.Smooth ((V : X₁.Opens).ι ≫ π) := inferInstance
  have hcomp : ∀ A : X.IdealSheafData,
      A.comap ((V : X₁.Opens).ι ≫ π) = (A.comap π).comap (V : X₁.Opens).ι := by
    intro A
    simp [Scheme.IdealSheafData.comap_comp]
  have w812489 : ((V : X₁.Opens).ι ≫ π) ≫ p = (V : X₁.Opens).ι ≫ (π ≫ p) := Category.assoc _ _ _
  have h1 := w042610 k p ((V : X₁.Opens).ι ≫ π) j I
  have h2 := w042610 k (π ≫ p) (V : X₁.Opens).ι j (I.comap π)
  rw [hcomp I] at h1
  rw [w427342 k (((V : X₁.Opens).ι ≫ π) ≫ p)
      ((V : X₁.Opens).ι ≫ (π ≫ p)) w812489 j ((I.comap π).comap (V : X₁.Opens).ι)] at h1
  have key : ((w636749 k p j I).comap π).comap (V : X₁.Opens).ι
      = (w636749 k (π ≫ p) j (I.comap π)).comap (V : X₁.Opens).ι := by
    rw [← hcomp (w636749 k p j I), ← h1]
    exact h2
  exact w878058 V key

theorem w927839 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w512847 : w537593 p Z E) (hπ : w718279 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) (hj : j ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w512847 hπ
    (w636749 k p j I).comap π ≤
      w642662 π Z ^ (m - j) *
        w636749 k (π ≫ p) j (w419789 π Z I m hπ hI) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w512847 hπ
  refine w868422 ?_
  intro x
  by_cases hxs : π.base x ∈ Z.support
  · obtain ⟨U, hxU, n, c, a, S, -, -, -, hZU⟩ := w512847.w196662 hxs
    obtain ⟨U₀, w772404, w324712⟩ := w964832 (π.base x) U hxU
    have hle : (U₀ : X.Opens) ≤ U := w324712
    set c₀ := c.v243971 hle with hc₀
    have w774986 : w360251 Z (U₀ : X.Opens) = c₀.w230504 S := by
      rw [hc₀]
      exact w575961 hle c Z S hZU
    have hx' : x ∈ π ⁻¹ᵁ (U₀ : X.Opens) := w772404
    obtain ⟨s, hs, hxB⟩ := w286857 π c₀ S hπ w774986 x hx'
    set w708367 := w966279 π c₀ S hπ w774986 s hs with hBc
    obtain ⟨V, hxV, w541937⟩ := w964832 x w708367.domain hxB
    refine ⟨V, hxV, ?_⟩
    have w163153 : (V : X₁.Opens) ≤ w708367.domain := w541937
    have hVU : (V : X₁.Opens) ≤ π ⁻¹ᵁ (U₀ : X.Opens) := le_trans w163153 w708367.w806573
    set w246706 := w708367.w667821.v243971 w163153 with w093242
    have w733370 : ∀ i : Fin n,
        w246706.v724479 i = (X₁.presheaf.map (homOfLE w163153).op).hom (w708367.w667821.v724479 i) := by
      intro i
      rw [w093242]
      exact w624375.w415454 w708367.w667821 w163153 i
    have hE : (w642662 π Z).ideal V = Ideal.span {w246706.v724479 s} := by
      have h1 : w360251 (w642662 π Z) (V : X₁.Opens) = w246706.w230504 {s} := by
        rw [w093242]
        exact w575961 w163153 w708367.w667821 (w642662 π Z) {s}
          (w708367.w040769 Z hs w774986)
      have h2 := w624375.w301477 w246706 V.2 (w642662 π Z) {s} h1
      simpa using h2
    have w743414 : ∀ (t : ℕ) (C : X₁.IdealSheafData),
        (w642662 π Z ^ t * C).ideal V = Ideal.span {w246706.v724479 s ^ t} * C.ideal V := by
      intro t C
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show (w642662 π Z).ideal V ^ t * C.ideal V
        = Ideal.span {w246706.v724479 s ^ t} * C.ideal V
      rw [hE, Ideal.span_singleton_pow]
    let w146699 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, (U₀ : X.Opens)) := c₀.algebra
    let w991407 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X₁, (V : X₁.Opens)) := w246706.algebra
    let w435535 : Algebra k Γ(X, (U₀ : X.Opens)) := w574930 k p (U₀ : X.Opens)
    let w806917 : Algebra k Γ(X₁, (V : X₁.Opens)) := w574930 k (π ≫ p) (V : X₁.Opens)
    have w750695 := c₀.v648322
    have w110466 := w246706.v648322
    have w769474 := c₀.w808649 U₀.2
    have w225022 := w246706.w808649 V.2
    let w306849 : Γ(X, (U₀ : X.Opens)) →ₐ[k] Γ(X₁, (V : X₁.Opens)) :=
      { (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom with
        commutes' := fun a => w115742 k p π _ _ hVU a }
    have hφ : ∀ y : Γ(X, (U₀ : X.Opens)), w306849 y
        = (X₁.presheaf.map (homOfLE w163153).op).hom
            ((π.appLE (U₀ : X.Opens) w708367.domain w708367.w806573).hom y) := by
      intro y
      show (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom y = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have w428092 : ∀ J : Ideal Γ(X, (U₀ : X.Opens)),
        Ideal.map w306849 J
          = Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom J := fun J => rfl
    have w899777 : ∀ i : ULift.{u} (Fin n),
        @w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ w146699 i
          = c₀.v724479 i.down := by
      rintro ⟨i⟩
      exact c₀.w603858 i
    have w992562 : ∀ i : ULift.{u} (Fin n),
        @w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ w991407 i
          = w246706.v724479 i.down := by
      rintro ⟨i⟩
      exact w246706.w603858 i
    have w384202 :
        @w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ w991407
          (ULift.up s) = w246706.v724479 s := w246706.w603858 s
    have w660186 : ∀ i ∈ w124709 n S, i ≠ (ULift.up s : ULift.{u} (Fin n)) →
        w306849 (@w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ w146699 i)
          = @w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ w991407 i *
            @w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ w991407
              (ULift.up s) := by
      intro i hi his
      have w986282 : i.down ≠ s := fun hh => his (ULift.ext i (ULift.up s) hh)
      have hmem : i.down ∈ S := w280102 hi
      rw [w899777 i, w992562 i, w384202]
      rw [hφ, w708367.w198486 i.down hmem w986282, map_mul, w733370, w733370]
    have w890153 : w306849 (@w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ w146699
          (ULift.up s))
        = @w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ w991407
            (ULift.up s) := by
      rw [w899777 (ULift.up s), w384202]
      rw [hφ, w708367.w724764, w733370]
    have hout : ∀ i ∉ w124709 n S,
        w306849 (@w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ w146699 i)
          = @w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ w991407 i := by
      intro i hi
      have w759487 : i.down ∉ S := fun hh => hi ((w087018 S i).mpr hh)
      rw [w899777 i, w992562 i]
      rw [hφ, w708367.w646036 i.down w759487, w733370]
    have w941848 : (ULift.up s : ULift.{u} (Fin n)) ∈ w124709 n S := w781458 hs
    have hnzd : @w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ w991407
        (ULift.up s) ∈ nonZeroDivisors Γ(X₁, (V : X₁.Opens)) := by
      rw [w384202]
      exact w224341 V.2 w246706 s
    have w513829 : Ideal.map w306849 (I.ideal U₀) ≤
        Ideal.span {(@w165449.v724479 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ w991407
          (ULift.up s)) ^ m} * (w419789 π Z I m hπ hI).ideal V := by
      have h1 : Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom (I.ideal U₀)
          ≤ (I.comap π).ideal V :=
        I.w885584 π U₀ V hVU
      rw [← w270195 π Z I m hπ hI,
        w743414 m (w419789 π Z I m hπ hI)] at h1
      rw [w384202, w428092]
      exact h1
    have w633072 := w165449.w077314 k (ULift.{u} (Fin n))
      Γ(X, (U₀ : X.Opens)) Γ(X₁, (V : X₁.Opens)) w306849 (w124709 n S) (ULift.up s)
      w660186 w890153 hout w941848 hnzd (I.ideal U₀) ((w419789 π Z I m hπ hI).ideal V) m w513829 j hj
    rw [w384202] at w633072
    rw [(w636749 k p j I).w513275 π U₀ V hVU,
      w573642,
      w743414 (m - j) (w636749 k (π ≫ p) j (w419789 π Z I m hπ hI)),
      w573642, ← w428092]
    exact w633072
  · have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
      w611029 X X₁ π Z hπ
    have hx : x ∈ π ⁻¹ᵁ Z.support.compl := by exact hxs
    obtain ⟨V, hxV, hVW, heq⟩ :=
      w945058 k p π Z.support.compl x hx j I
    refine ⟨V, hxV, ?_⟩
    rw [heq]
    have h2 := w791616 k (π ≫ p) (w642662 π Z)
      (w419789 π Z I m hπ hI) m j hj
    rw [w270195 π Z I m hπ hI] at h2
    exact Scheme.IdealSheafData.le_def.mp h2 V

theorem w885642 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I : X.IdealSheafData) (E : List X.IdealSheafData) (w512847 : w537593 p Z E) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) :
    w636749 k p j I ≤ Z ^ (m - j) :=
  w545916 p Z (w636749 k p j I) E w512847 (m - j)
    (Set.Subset.trans (w352192 Z I m hI)
      (w071150 k p I j m))

end w947660
