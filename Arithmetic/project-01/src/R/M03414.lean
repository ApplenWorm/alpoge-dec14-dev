import Mathlib
import R.M07676
import R.M73586
import R.M66304
import R.M53536
import R.M28711
import R.M58397
import R.M68617
import R.M78761
import R.M82921
import R.M86799
import R.M67315
import R.M97060
import R.M29553
import R.M12810
import R.M91027
import R.M19502
import R.M42939
import R.M17238
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w999537 {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∈ (w360251 K V).support ↔ V.ι v ∈ K.support := by
  rw [w830706]
  have h : (↑(K.comap V.ι).support : Set ↥V.toScheme) = ⇑V.ι ⁻¹' (↑K.support : Set ↥Y) :=
    w799235 V.ι K
  exact Set.ext_iff.mp h v

theorem w390883 {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∉ (w360251 K V).support ↔ V.ι v ∉ K.support :=
  not_congr (w999537 K V v)

theorem w568753 {X X₁ : Scheme.{u}}
    [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (x₁ : ↥X₁)
    (hx₁ : π x₁ ∉ Z.support) :
    ∃ V : X₁.Opens, x₁ ∈ V ∧
      w360251 (D.comap π) V =
        w360251 (w138317 π Z D) V * w360251 (w642662 π Z) V ^ 1 := by
  refine ⟨π ⁻¹ᵁ Z.support.compl, hx₁, ?_⟩
  rw [w719783 π Z D _ le_rfl,
    w955913 π Z _ le_rfl, pow_one,
    Scheme.IdealSheafData.mul_top]

theorem w290177 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (Z D : X.IdealSheafData) (S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S)
    (w512847 : w360251 Z U = c.w230504 S)
    (hD : w360251 D U = c.w230504 {j}) :
    (↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X) := by
  have hle : w360251 D U ≤ w360251 Z U := by
    rw [hD, w512847]
    exact c.w119224 (Finset.singleton_subset_iff.mpr hj)
  intro x hx
  obtain ⟨v, w573381⟩ : ∃ v : ↥U.toScheme, U.ι v = x := ⟨⟨x, hx.2⟩, rfl⟩
  have h1 : v ∈ (w360251 Z U).support := by
    rw [w999537, w573381]
    exact hx.1
  have h2 : v ∈ (w360251 D U).support := Scheme.IdealSheafData.support_antitone hle h1
  rw [w999537, w573381] at h2
  exact h2

theorem w418833 {X : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : w624375 p U m) (Z D : X.IdealSheafData)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S)
    (w512847 : w360251 Z U = c.w230504 S)
    (hD : w360251 D U = c.w230504 {j})
    (x : ↥X) (hxU : x ∈ U) (w859824 : x ∈ Z.support) :
    ¬ ((↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X)) := by
  intro hsub
  obtain ⟨i, hi⟩ := w695951 m S hj
  have hD' : w360251 D U = c.w230504 {w677404 m S i} := by
    rw [hi]; exact hD
  have hG : w360251 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)
      = (c.w417310 hU Z S w512847).w230504 {i} :=
    c.w886291 hU Z S w512847 i D hD'
  have w846563 : w700544 (w360251 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)) := by
    refine w323596
      (p := (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) _ ?_
    intro y
    refine ⟨⊤, trivial, m - S.card, (c.w417310 hU Z S w512847).w268382 ⊤,
      Or.inr ⟨i, ?_⟩⟩
    rw [hG]
    exact (c.w417310 hU Z S w512847).w928003 ⊤ {i}
  have w264725 : ∀ y : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme,
      y ∈ (w360251 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).support := by
    intro y
    rw [w999537]
    have hyU : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (U : Set ↥X) := y.2
    have w687878 : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑Z.support : Set ↥X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι Z]
      exact Set.mem_range_self _
    have hmem : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑D.support : Set ↥X) :=
      hsub ⟨w687878, hyU⟩
    have h2 : ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈
        (↑(D.comap Z.subschemeι).support : Set ↥Z.subscheme) := by
      rw [w799235 Z.subschemeι D]
      exact hmem
    exact h2
  obtain ⟨z, hz⟩ : ∃ z : ↥Z.subscheme, Z.subschemeι z = x := by
    have hxr : x ∈ Set.range (⇑Z.subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι Z]
      exact w859824
    exact hxr
  have w453528 : z ∈ Z.subschemeι ⁻¹ᵁ U := by
    show Z.subschemeι z ∈ U
    rw [hz]
    exact hxU
  obtain ⟨y₀, -⟩ : ∃ y₀ : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme, (Z.subschemeι ⁻¹ᵁ U).ι y₀ = z :=
    ⟨⟨z, w453528⟩, rfl⟩
  exact w846563.w681368
    (irreducibleComponent_mem_irreducibleComponents y₀) (fun w _ => w264725 w)

theorem w125110 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
      w537593 T.w011900 Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (w138317 π Z D).comap U'.ι * ((w642662 π Z).comap U'.ι) ^ ε := by
  intro T hV Z w352469 w937731 X' π hπ D hD x'
  have : AlgebraicGeometry.IsNoetherian T.scheme := hV.v980632
  have : NoetherianSpace ↥T.scheme := inferInstance
  have : AlgebraicGeometry.IsNoetherian X' := w090975 hπ
  have : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  by_cases hx : π x' ∈ Z.support
  · obtain ⟨U, hxU, m, c, a, S, w065814, hnone, hsome, hZU⟩ := w937731.w196662 hx
    obtain ⟨i, hi, w793388⟩ := List.mem_iff_getElem.mp hD
    have hx'U : x' ∈ π ⁻¹ᵁ U := hxU
    obtain ⟨s, hs, B, w847548⟩ :
        ∃ (s : Fin m) (_ : s ∈ S) (B : w248731 π c S s), x' ∈ B.domain := by
      obtain ⟨s, hs, hmem⟩ := w286857 π c S hπ hZU x' hx'U
      exact ⟨s, hs, _, hmem⟩
    cases hai : a i with
    | none =>
      have w012884 : w360251 D U = ⊤ := by
        have h1 := hnone i hi hai
        rwa [w793388] at h1
      refine ⟨B.domain, 0, w847548, Or.inl rfl, ?_, ?_⟩
      · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
        obtain ⟨V, hxV, w968096⟩ := hV'
        exact absurd (w968096 ⟨hx, hxV⟩)
          (w762978 D U _ hxU w012884)
      · show w360251 (D.comap π) B.domain =
          w360251 (w138317 π Z D) B.domain *
            w360251 (w642662 π Z) B.domain ^ 0
        rw [B.w898461 D w012884, B.w931185 Z D w012884,
          pow_zero, mul_one]
    | some t =>
      have w641463 : w360251 D U = c.w230504 {t} := by
        have h1 := hsome i hi t hai
        rwa [w793388] at h1
      by_cases htS : t ∈ S
      · by_cases w082701 : t = s
        · rw [w082701] at w641463
          have w854758 : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              w290177 T.w011900 c Z D S s hs hZU w641463⟩
          refine ⟨B.domain, 1, w847548, Or.inr rfl, ⟨fun _ => w854758, fun _ => rfl⟩, ?_⟩
          show w360251 (D.comap π) B.domain =
            w360251 (w138317 π Z D) B.domain *
              w360251 (w642662 π Z) B.domain ^ 1
          rw [B.w931822 D w641463,
            B.w411354 Z D hs hZU w641463,
            B.w040769 Z hs hZU, pow_one,
            Scheme.IdealSheafData.top_mul]
        · have w854758 : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              w290177 T.w011900 c Z D S t htS hZU w641463⟩
          refine ⟨B.domain, 1, w847548, Or.inr rfl, ⟨fun _ => w854758, fun _ => rfl⟩, ?_⟩
          show w360251 (D.comap π) B.domain =
            w360251 (w138317 π Z D) B.domain *
              w360251 (w642662 π Z) B.domain ^ 1
          rw [B.w655632 D t htS w082701 w641463,
            B.w188167 Z D hs hZU t htS w082701 w641463,
            B.w040769 Z hs hZU, pow_one]
      · refine ⟨B.domain, 0, w847548, Or.inl rfl, ?_, ?_⟩
        · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
          exfalso
          obtain ⟨V, hxV, w968096⟩ := hV'
          obtain ⟨W, hxW, w571209⟩ :
              ∃ W : T.scheme.affineOpens, π x' ∈ W.1 ∧ W.1 ≤ U ⊓ V := by
            apply Scheme.w419453
            exact (⟨hxU, hxV⟩ : π x' ∈ U ⊓ V)
          have hWU : W.1 ≤ U := w571209.trans inf_le_left
          have hWV : W.1 ≤ V := w571209.trans inf_le_right
          have hZW := w575961 hWU c Z S hZU
          have w102958 := w575961 hWU c D {t} w641463
          refine w418833 T.w011900 W.2
            (c.v243971 hWU) Z D S t htS hZW w102958 (π x') hxW hx ?_
          intro w hw
          exact w968096 ⟨hw.1, SetLike.coe_subset_coe.mpr hWV hw.2⟩
        · show w360251 (D.comap π) B.domain =
            w360251 (w138317 π Z D) B.domain *
              w360251 (w642662 π Z) B.domain ^ 0
          rw [B.w558462 D t htS w641463,
            B.w582536 Z D hs hZU t htS w641463, pow_zero, mul_one]
  · obtain ⟨V, hxV, w833412⟩ := w568753 π Z D x' hx
    refine ⟨V, 1, hxV, Or.inr rfl, ?_, w833412⟩
    refine ⟨fun _ => ⟨Z.support.compl, hx, ?_⟩, fun _ => rfl⟩
    intro y hy
    exact absurd hy.1 hy.2

end w947660

end
