import Mathlib
import R.M43716
import R.M66304
import R.M53536
import R.M28711
import R.M30696
import R.M40120
import R.M58397
import R.M09965
import R.M68617
import R.M69369
import R.M78761
import R.M82921
import R.M86799
import R.M86160
import R.M88175
import R.M97060
import R.M61815
import R.M83289
import R.M26590
import R.M07719
import R.M25312
import R.M74765
import R.M29073
import R.M17658
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

private theorem w186894 {Y : Scheme.{u}} (A B : Y.IdealSheafData) (V : Y.affineOpens) :
    (A * B).ideal V = A.ideal V * B.ideal V := rfl

private theorem w997137 {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ)
    (V : Y.affineOpens) : (A ^ n).ideal V = A.ideal V ^ n :=
  congrFun (Scheme.IdealSheafData.ideal_pow A n) V

private theorem w050886 {Y : Scheme.{u}} (V : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal V = ⊤ := by simp

private theorem w112778 {Y : Scheme.{u}} (V : Y.Opens) :
    w360251 (⊤ : Y.IdealSheafData) V = ⊤ := Scheme.IdealSheafData.comap_top _

private theorem w423478 {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B)
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := h V

private theorem w509198 {R S : Type u} [CommRing R] [CommRing S] {F G : Type u}
    [FunLike F R S] [RingHomClass F R S] [FunLike G R S] [RingHomClass G R S]
    (f : F) (g : G) (h : ∀ x, f x = g x) (I : Ideal R) :
    Ideal.map f I = Ideal.map g I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h x]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← h x]
    exact Ideal.mem_map_of_mem _ hx

private theorem w261696 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {Y : Scheme.{u}} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType q] [LocallyOfFiniteType q'] (h : q = q') (P : Y.IdealSheafData) (r : ℕ)
    (I : Y.IdealSheafData) :
    w376506 k q P r I = w376506 k q' P r I := by
  subst h
  rfl

theorem w674259 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x₁ : ↥X₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ W)
    (a : ℕ) (P K : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((w376506 k p P a K).comap π).ideal V =
        (w376506 k (π ≫ p) (P.comap π) a (K.comap π)).ideal V := by
  obtain ⟨⟨V, w440107⟩, hxV, hVU⟩ :
      ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W := by
    apply AlgebraicGeometry.Scheme.w419453
    exact hx₁
  refine ⟨⟨V, w440107⟩, hxV, hVU, ?_⟩
  have : IsOpenImmersion (π ∣_ W) := inferInstance
  have : LocallyOfFiniteType (W.ι ≫ p) := inferInstance
  have : LocallyOfFiniteType ((π ∣_ W) ≫ (W.ι ≫ p)) := inferInstance
  have : LocallyOfFiniteType ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) := inferInstance
  have hq : (π ∣_ W) ≫ (W.ι ≫ p) = (π ⁻¹ᵁ W).ι ≫ (π ≫ p) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hP : (P.comap W.ι).comap (π ∣_ W) = (P.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have hKc : (K.comap W.ι).comap (π ∣_ W) = (K.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e1 : ((w376506 k p P a K).comap π).comap (π ⁻¹ᵁ W).ι
      = ((w376506 k p P a K).comap W.ι).comap (π ∣_ W) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e2 : ((w376506 k p P a K).comap W.ι).comap (π ∣_ W)
      = (w376506 k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W) := by
    rw [w354666 k p W.ι P K a]
  have w694113 : (w376506 k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W)
      = w376506 k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
          ((K.comap W.ι).comap (π ∣_ W)) :=
    w354666 k (W.ι ≫ p) (π ∣_ W) (P.comap W.ι)
      (K.comap W.ι) a
  have w033666 : w376506 k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
        ((K.comap W.ι).comap (π ∣_ W))
      = w376506 k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) := by
    rw [hP, hKc]
    exact w261696 k hq _ _ _
  have w574061 : (w376506 k (π ≫ p) (P.comap π) a (K.comap π)).comap (π ⁻¹ᵁ W).ι
      = w376506 k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) :=
    w354666 k (π ≫ p) (π ⁻¹ᵁ W).ι (P.comap π) (K.comap π) a
  have w137697 : w360251 ((w376506 k p P a K).comap π) (π ⁻¹ᵁ W)
      = w360251 (w376506 k (π ≫ p) (P.comap π) a (K.comap π)) (π ⁻¹ᵁ W) :=
    e1.trans (e2.trans (w694113.trans (w033666.trans w574061.symm)))
  exact w784628 _ _ ⟨V, w440107⟩ (w947660.w825490 hVU w137697)

theorem w021840 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (w937731 : w537593 p Z (H :: E)) (w523757 : H ≤ Z) (hπ : w718279 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      ((w376506 k p H a K).comap π).ideal V ≤
        (w642662 π Z ^ (c - a) *
            w376506 k (π ≫ p) (w138317 π Z H) a
              (w419789 π Z K c hπ hK)).ideal V := by
  have w387345 : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
  obtain ⟨w647341, w772404, m, c0, S, aH, w712124, w019127, w201900, w719987, -, -, -, -⟩ :=
    w937731.w400040 hx₁
  obtain ⟨⟨U, w581553⟩, hxU, w892370⟩ :
      ∃ V : X.affineOpens, π.base x₁ ∈ V.1 ∧ V.1 ≤ w647341 := by
    apply AlgebraicGeometry.Scheme.w419453
    exact w772404
  let c1 : w624375 p U m := c0.v243971 w892370
  have w081952 : w360251 Z U = c1.w230504 S :=
    w575961 w892370 c0 Z S w019127
  have w785401 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hsS, w879599⟩ := w286857 π c1 S hπ w081952 x₁ w785401
  let w858269 : w248731 π c1 S s := w966279 π c1 S hπ w081952 s hsS
  have w867644 : x₁ ∈ w858269.domain := w879599
  obtain ⟨w105420, w541937, w511661, w612462⟩ := w858269.w128985 x₁ w867644
  let B : w248731 π c1 S s := w858269.v092244 w105420 w541937
  have hdom : B.domain = w105420 := w248731.w896809 w858269 w105420 w541937
  have w908729 : IsAffineOpen B.domain := by rw [hdom]; exact w511661
  have w493077 : x₁ ∈ B.domain := by rw [hdom]; exact w612462
  have w565702 : w360251 (w642662 π Z) B.domain = B.w667821.w230504 {s} :=
    B.w040769 Z hsS w081952
  have w514019 : (w642662 π Z).ideal ⟨B.domain, w908729⟩
      = Ideal.span {B.w667821.v724479 s} := by
    have h := w624375.w301477 B.w667821 w908729 (w642662 π Z) {s} w565702
    simpa using h
  refine ⟨⟨B.domain, w908729⟩, w493077, ?_⟩
  have w445136 : w360251 (w138317 π Z H) B.domain = ⊤ →
      ((w376506 k p H a K).comap π).ideal ⟨B.domain, w908729⟩ ≤
        (w642662 π Z ^ (c - a) *
            w376506 k (π ≫ p) (w138317 π Z H) a
              (w419789 π Z K c hπ hK)).ideal ⟨B.domain, w908729⟩ := by
    intro hST
    have w294418 : w360251 (w138317 π Z H) B.domain
        = w360251 (⊤ : X₁.IdealSheafData) B.domain := by
      rw [hST, w112778]
    have w233774 : (w138317 π Z H).ideal ⟨B.domain, w908729⟩ = ⊤ :=
      (w784628 _ _ ⟨B.domain, w908729⟩ w294418).trans (w050886 _)
    have h1 : (w376506 k p H a K).ideal ⟨U, w581553⟩ ≤
        (w636749 k p a K).ideal ⟨U, w581553⟩ :=
      w423478 (w803401 k p H a K) _
    have h2 : ((w376506 k p H a K).comap π).ideal ⟨B.domain, w908729⟩ ≤
        ((w636749 k p a K).comap π).ideal ⟨B.domain, w908729⟩ := by
      rw [Scheme.IdealSheafData.w513275 (w376506 k p H a K) π
          ⟨U, w581553⟩ ⟨B.domain, w908729⟩ B.w806573,
        Scheme.IdealSheafData.w513275 (w636749 k p a K) π
          ⟨U, w581553⟩ ⟨B.domain, w908729⟩ B.w806573]
      exact Ideal.map_mono h1
    have h3 := w927839 k p π Z (H :: E) w937731 hπ
      K c hK a ha
    refine le_trans h2 (le_trans (w423478 h3 ⟨B.domain, w908729⟩) (le_of_eq ?_))
    rw [w186894, w186894, w494254, w573642,
      w233774, w852391]
  cases w934672 : aH with
  | none =>
      have w107961 : w360251 H U = ⊤ := w723250 H w892370 (w201900 w934672)
      exact w445136 (B.w931185 Z H w107961)
  | some t =>
      have w107961 : w360251 H U = c1.w230504 {t} :=
        w575961 w892370 c0 H {t} (w719987 t w934672)
      by_cases w082701 : t = s
      · subst w082701
        exact w445136 (B.w411354 Z H hsS w081952 w107961)
      · have htS : t ∈ S :=
          w269601 w581553 c1 Z H S t w523757 w107961 w081952 (π.base x₁) hxU hx₁
        have w885992 : w360251 (w138317 π Z H) B.domain = B.w667821.w230504 {t} :=
          B.w188167 Z H hsS w081952 t htS w082701 w107961
        have w252812 : H.ideal ⟨U, w581553⟩ = Ideal.span {c1.v724479 t} := by
          have h := w624375.w301477 c1 w581553 H {t} w107961
          simpa using h
        have w356982 : (w138317 π Z H).ideal ⟨B.domain, w908729⟩
            = Ideal.span {B.w667821.v724479 t} := by
          have h := w624375.w301477 B.w667821 w908729 (w138317 π Z H) {t} w885992
          simpa using h
        let w146699 : Algebra k Γ(X, U) := w574930 k p U
        let w474799 : Algebra k Γ(X₁, B.domain) := w574930 k (π ≫ p) B.domain
        have hcomm : ∀ r : k,
            (π.appLE U B.domain B.w806573).hom (w966520 k p U r)
              = w966520 k (π ≫ p) B.domain r :=
          w115742 k p π U B.domain B.w806573
        let φ : Γ(X, U) →ₐ[k] Γ(X₁, B.domain) :=
          { toRingHom := (π.appLE U B.domain B.w806573).hom
            commutes' := hcomm }
        have hφ : ∀ x, φ x = (π.appLE U B.domain B.w806573).hom x := fun _ => rfl
        have w136926 : ∀ I : Ideal Γ(X, U),
            Ideal.map φ I = Ideal.map (π.appLE U B.domain B.w806573).hom I :=
          fun I => w509198 φ (π.appLE U B.domain B.w806573).hom hφ I
        have w899777 : ∀ i : ULift.{u} (Fin m),
            @w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i
              = c1.v724479 i.down :=
          fun i => w624375.w603858 c1 i.down
        have w931693 : ∀ i : ULift.{u} (Fin m),
            @w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.w667821.algebra i
              = B.w667821.v724479 i.down :=
          fun i => w624375.w603858 B.w667821 i.down
        have w446954 : @w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
            (ULift.up t) = c1.v724479 t := w624375.w603858 c1 t
        have w216226 : @w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.w667821.algebra (ULift.up t) = B.w667821.v724479 t :=
          w624375.w603858 B.w667821 t
        have w387390 : @w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.w667821.algebra (ULift.up s) = B.w667821.v724479 s :=
          w624375.w603858 B.w667821 s
        have w660186 : ∀ i ∈ w124709 m S, i ≠ (ULift.up s : ULift.{u} (Fin m)) →
            φ (@w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              (@w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.w667821.algebra i) *
                (@w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.w667821.algebra (ULift.up s)) := by
          intro i hi w713276
          rw [w899777 i, w931693 i, w931693 (ULift.up s), hφ]
          exact B.w198486 i.down (w280102 hi)
            (fun h => w713276 (congrArg ULift.up h))
        have w547274 : φ (@w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
              (ULift.up s))
            = @w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.w667821.algebra
              (ULift.up s) := by
          rw [w899777 (ULift.up s), w931693 (ULift.up s), hφ]
          exact B.w724764
        have hout : ∀ i ∉ w124709 m S,
            φ (@w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              @w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.w667821.algebra i := by
          intro i hi
          rw [w899777 i, w931693 i, hφ]
          exact B.w646036 i.down (fun h => hi (w781458 h))
        have hnzd : (@w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.w667821.algebra (ULift.up s)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
          rw [w387390]
          exact w224341 w908729 B.w667821 s
        have w513829 : Ideal.map φ (K.ideal ⟨U, w581553⟩) ≤
            Ideal.span {(@w165449.v724479 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.w667821.algebra (ULift.up s)) ^ c} *
              (w419789 π Z K c hπ hK).ideal ⟨B.domain, w908729⟩ := by
          rw [w387390, w136926]
          refine le_of_eq ?_
          rw [← Ideal.span_singleton_pow, ← w514019, ← w997137, ← w186894,
            w270195 π Z K c hπ hK]
          exact (Scheme.IdealSheafData.w513275 K π ⟨U, w581553⟩
            ⟨B.domain, w908729⟩ B.w806573).symm
        have key := @w165449.w623217 k _ (ULift.{u} (Fin m))
          (Classical.decEq (ULift.{u} (Fin m)))
          Γ(X, U) _ (w574930 k p U) c1.algebra c1.v648322
          (c1.w808649 w581553)
          Γ(X₁, B.domain) _ (w574930 k (π ≫ p) B.domain) B.w667821.algebra
          B.w667821.v648322 (B.w667821.w808649 w908729)
          φ (w124709 m S) (ULift.up s) _
          w660186 w547274 hout (w781458 hsS) hnzd (ULift.up t) (w781458 htS)
          (fun h => w082701 (congrArg ULift.down h))
          (K.ideal ⟨U, w581553⟩) ((w419789 π Z K c hπ hK).ideal ⟨B.domain, w908729⟩)
          c w513829 a ha
        rw [w446954, w387390, w216226, w136926] at key
        rw [Scheme.IdealSheafData.w513275 (w376506 k p H a K) π
            ⟨U, w581553⟩ ⟨B.domain, w908729⟩ B.w806573,
          w494254, w252812, w186894, w997137, w514019,
          w494254, w356982, Ideal.span_singleton_pow]
        exact key

theorem w456427 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (w937731 : w537593 p Z (H :: E)) (w523757 : H ≤ Z) (hπ : w718279 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
    (w376506 k p H a K).comap π ≤
      w642662 π Z ^ (c - a) *
        w376506 k (π ≫ p) (w138317 π Z H) a
          (w419789 π Z K c hπ hK) := by
  have w387345 : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
  refine w868422 ?_
  intro y
  by_cases hy : π.base y ∈ Z.support
  · exact w021840 k p π Z H E w937731 w523757 hπ K c hK a ha
      y hy
  · have : IsIso (π ∣_ Z.support.compl) :=
      w810514 hπ Z.support.compl (fun x hx => hx)
    have w072924 : y ∈ π ⁻¹ᵁ Z.support.compl := hy
    obtain ⟨V, hyV, hVW, heq⟩ :=
      w674259 k p π Z.support.compl y w072924 a H K
    have w578636 : w360251 (w642662 π Z) V.1
        = w360251 (⊤ : X₁.IdealSheafData) V.1 := by
      rw [w955913 π Z V.1 hVW, w112778]
    have w736808 : (w642662 π Z).ideal V = ⊤ :=
      (w784628 _ _ V w578636).trans (w050886 _)
    have w340636 : (w138317 π Z H).ideal V = (H.comap π).ideal V :=
      w784628 _ _ V
        (w719783 π Z H V.1 hVW)
    have w218576 : (w419789 π Z K c hπ hK).ideal V = (K.comap π).ideal V := by
      have h := congrArg (fun A : X₁.IdealSheafData => A.ideal V)
        (w270195 π Z K c hπ hK)
      simp only [w186894, w997137, w736808] at h
      rw [← Ideal.one_eq_top, one_pow, one_mul] at h
      exact h
    have w471838 : (w642662 π Z ^ (c - a) *
          w376506 k (π ≫ p) (w138317 π Z H) a
            (w419789 π Z K c hπ hK)).ideal V
        = (w376506 k (π ≫ p) (H.comap π) a (K.comap π)).ideal V := by
      rw [w186894, w997137, w736808, ← Ideal.one_eq_top, one_pow, one_mul,
        w494254, w494254, w340636, w218576]
    exact ⟨V, hyV, le_of_eq (heq.trans w471838.symm)⟩

theorem w428016 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (w937731 : w537593 p Z (H :: E)) (w523757 : H ≤ Z) (hπ : w718279 π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (w189426 : w376506 k p H a K ≤ Z ^ (c - a)) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
    w419789 π Z (w376506 k p H a K) (c - a) hπ w189426 ≤
      w376506 k (π ≫ p) (w138317 π Z H) a
        (w419789 π Z K c hπ hK) := by
  have w387345 : AlgebraicGeometry.Smooth (π ≫ p) := w335140 w937731 hπ
  have w355375 : w700544 (w642662 π Z) := hπ.1
  refine (w355375.pow (c - a)).w767688 ?_
  rw [w270195 π Z (w376506 k p H a K) (c - a) hπ w189426]
  exact w456427 k p π Z H E w937731 w523757 hπ K c hK
    a ha

end w947660
