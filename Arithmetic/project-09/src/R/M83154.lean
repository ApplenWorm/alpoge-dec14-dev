import Mathlib
import R.M47406
import R.M43716
import R.M66304
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

def w991872 {A : Type*} [CommRing A] (J : Ideal A) (a : A) : Ideal A where
  carrier := {x : A | ∃ n : ℕ, a ^ n * x ∈ J}
  zero_mem' := by
    refine ⟨0, ?_⟩
    simp
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have h : a ^ (n + m) * (x + y) = a ^ m * (a ^ n * x) + a ^ n * (a ^ m * y) := by ring
    rw [h]
    exact J.add_mem (J.mul_mem_left _ hn) (J.mul_mem_left _ hm)
  smul_mem' := by
    rintro c x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : a ^ n * (c • x) = c * (a ^ n * x) := by
      rw [smul_eq_mul]; ring
    rw [h]
    exact J.mul_mem_left _ hn

theorem w286606 {A : Type*} [CommRing A] (J : Ideal A) (a x : A) :
    x ∈ w991872 J a ↔ ∃ n : ℕ, a ^ n * x ∈ J := Iff.rfl

theorem w709805 {A : Type*} [CommRing A] (J : Ideal A) (a : A) :
    J ≤ w991872 J a := by
  intro x hx
  refine ⟨0, ?_⟩
  simpa using hx

theorem w314346 {A : Type*} [CommRing A] (J : Ideal A) (a x : A)
    (h : a * x ∈ w991872 J a) : x ∈ w991872 J a := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  have e : a ^ (n + 1) * x = a ^ n * (a * x) := by ring
  rw [e]
  exact hn

private theorem w490389 {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (J : Ideal A) (a : A) :
    (w991872 J a).map (algebraMap A B) ≤
      w991872 (J.map (algebraMap A B)) (algebraMap A B a) := by
  rw [Ideal.map_le_iff_le_comap]
  rintro x ⟨n, hn⟩
  rw [Ideal.mem_comap, w286606]
  refine ⟨n, ?_⟩
  have h := Ideal.mem_map_of_mem (algebraMap A B) hn
  rwa [map_mul, map_pow] at h

theorem w551741 {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (J : Ideal A) (a : A) :
    (w991872 J a).map (algebraMap A B) =
      w991872 (J.map (algebraMap A B)) (algebraMap A B a) := by
  refine le_antisymm (w490389 J a) ?_
  rintro y ⟨n, hy⟩
  obtain ⟨u, hu⟩ : ∃ u : A →ₗ[A] (A ⧸ J), u = J.mkQ ∘ₗ LinearMap.lsmul A A (a ^ n) := ⟨_, rfl⟩
  have w441061 : ∀ c : A, u c = 0 ↔ a ^ n * c ∈ J := by
    intro c
    rw [hu, LinearMap.comp_apply, LinearMap.lsmul_apply, Submodule.mkQ_apply, smul_eq_mul,
      Submodule.Quotient.mk_eq_zero]
  have hex : Function.Exact (LinearMap.ker u).subtype u := by
    intro c
    constructor
    · intro hc
      exact ⟨⟨c, hc⟩, rfl⟩
    · rintro ⟨⟨c, hc⟩, rfl⟩
      exact hc
  have w947021 : Function.Exact (LinearMap.lTensor B (LinearMap.ker u).subtype)
      (LinearMap.lTensor B u) := Module.Flat.lTensor_exact B hex
  have key : LinearMap.lTensor B u (y ⊗ₜ[A] (1 : A)) = 0 := by
    have w846686 : (Ideal.map (algebraMap A B) J : Ideal B)
        = Ideal.span (⇑(algebraMap A B) '' (J : Set A)) := rfl
    rw [w846686] at hy
    obtain ⟨k, cf, gg, hsum⟩ := Submodule.mem_span_set'.1 hy
    have hgg : ∀ i, ∃ c : A, c ∈ J ∧ algebraMap A B c = (gg i : B) := by
      intro i
      obtain ⟨c, hc1, w009678⟩ := (gg i).2
      exact ⟨c, hc1, w009678⟩
    choose c w277847 w586653 using hgg
    have e1 : LinearMap.lTensor B u (y ⊗ₜ[A] (1 : A)) = y ⊗ₜ[A] (J.mkQ (a ^ n)) := by
      rw [LinearMap.lTensor_tmul, hu]
      simp
    have e2 : (J.mkQ (a ^ n) : A ⧸ J) = (a ^ n) • (J.mkQ (1 : A)) := by
      rw [← map_smul]
      simp
    have w694113 : algebraMap A B (a ^ n) * y = ∑ i, c i • cf i := by
      rw [map_pow, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← w586653 i, smul_eq_mul, Algebra.smul_def]
      ring
    rw [e1, e2, ← TensorProduct.smul_tmul, Algebra.smul_def, w694113, TensorProduct.sum_tmul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [TensorProduct.smul_tmul]
    have hz : (c i) • (J.mkQ (1 : A)) = 0 := by
      have w922698 : (c i) • (J.mkQ (1 : A)) = J.mkQ (c i) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [w922698, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact w277847 i
    rw [hz, TensorProduct.tmul_zero]
  obtain ⟨w, hw⟩ := (w947021 (y ⊗ₜ[A] (1 : A))).1 key
  have main : ∀ z : TensorProduct A B (LinearMap.ker u),
      TensorProduct.rid A B (LinearMap.lTensor B (LinearMap.ker u).subtype z) ∈
        (w991872 J a).map (algebraMap A B) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b cc =>
        have hcc : (cc : A) ∈ w991872 J a := ⟨n, (w441061 _).1 cc.2⟩
        have h2 : algebraMap A B (cc : A) * b ∈ (w991872 J a).map (algebraMap A B) :=
          Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem (algebraMap A B) hcc)
        simpa [Algebra.smul_def] using h2
    | add z₁ z₂ h₁ h₂ =>
        rw [map_add, map_add]
        exact Ideal.add_mem _ h₁ h₂
  have hy2 : y = TensorProduct.rid A B (LinearMap.lTensor B (LinearMap.ker u).subtype w) := by
    rw [hw]
    simp
  rw [hy2]
  exact main w

private theorem w098455 {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (f : A) [IsLocalization.Away f B] (I : Ideal A) (x : A)
    (hx : algebraMap A B x ∈ I.map (algebraMap A B)) : ∃ n : ℕ, f ^ n * x ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) B] at hx
  obtain ⟨⟨i, m⟩, hxe⟩ := hx
  obtain ⟨p, hp⟩ := m.2
  have hp' : f ^ p = (m : A) := hp
  have h2 : algebraMap A B (x * (m : A)) = algebraMap A B (i : A) := by
    rw [map_mul]
    exact hxe
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) B).1 h2
  obtain ⟨q, hq⟩ := cc.2
  have hq' : f ^ q = (cc : A) := hq
  refine ⟨q + p, ?_⟩
  have h3 : f ^ (q + p) * x = (cc : A) * (x * (m : A)) := by
    rw [pow_add, hp', hq']; ring
  rw [h3, hcc]
  exact I.mul_mem_left _ i.2

private theorem w934232 {X : Scheme.{u}} (U : X.affineOpens)
    (f : Γ(X, U.1)) (I : Ideal Γ(X, U.1)) (x : Γ(X, U.1))
    (hx : (CommRingCat.Hom.hom (X.presheaf.map (homOfLE (X.basicOpen_le f)).op)) x ∈
      Ideal.map (CommRingCat.Hom.hom (X.presheaf.map (homOfLE (X.basicOpen_le f)).op)) I) :
    ∃ n : ℕ, f ^ n * x ∈ I := by
  have := U.2.isLocalization_basicOpen f
  exact w098455 (A := Γ(X, U.1)) (B := Γ(X, X.basicOpen f)) f I x hx

private theorem w902080 {X : Scheme.{u}} (U : X.Opens)
    (hU : IsAffineOpen U) (s : Set Γ(X, U))
    (hcov : ∀ y : X, y ∈ U → ∃ f ∈ s, y ∈ X.basicOpen f) :
    Ideal.span s = ⊤ := by
  by_contra w713276
  obtain ⟨m, hm, w387345⟩ := Ideal.exists_le_maximal _ w713276
  have hmp : m.IsPrime := hm.isPrime
  have hy : (IsAffineOpen.fromSpec hU).base ⟨m, hmp⟩ ∈ U := by
    have hr : (IsAffineOpen.fromSpec hU).base ⟨m, hmp⟩ ∈
        Set.range (IsAffineOpen.fromSpec hU).base := Set.mem_range_self _
    rwa [IsAffineOpen.range_fromSpec] at hr
  obtain ⟨f, w596599, hf⟩ := hcov _ hy
  have h1 : (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈
      (IsAffineOpen.fromSpec hU) ⁻¹ᵁ X.basicOpen f := hf
  rw [IsAffineOpen.fromSpec_preimage_basicOpen hU f] at h1
  exact ((PrimeSpectrum.mem_basicOpen f _).1 h1) (w387345 (Ideal.subset_span w596599))

private theorem w588760 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (U : X.affineOpens) (s : Set Γ(X, U.1)) (hs : Ideal.span s = ⊤)
    (h : ∀ f ∈ s, I.ideal (X.affineBasicOpen f) = J.ideal (X.affineBasicOpen f)) :
    I.ideal U = J.ideal U := by
  have key : ∀ P Q : X.IdealSheafData,
      (∀ f ∈ s, P.ideal (X.affineBasicOpen f) = Q.ideal (X.affineBasicOpen f)) →
      P.ideal U ≤ Q.ideal U := by
    intro P Q hPQ x hx
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs x ?_
    rintro ⟨f, hf⟩
    have h1 : (CommRingCat.Hom.hom (X.presheaf.map (homOfLE (X.basicOpen_le f)).op)) x ∈
        Ideal.map (CommRingCat.Hom.hom (X.presheaf.map (homOfLE (X.basicOpen_le f)).op))
          (Q.ideal U) := by
      rw [Q.2 U f, ← hPQ f hf, ← P.2 U f]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨m, hm⟩ := w934232 U f (Q.ideal U) x h1
    exact ⟨m, by simpa [smul_eq_mul] using hm⟩
  exact le_antisymm (key I J h) (key J I fun f hf => (h f hf).symm)

private theorem w243299 {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [AlgebraicGeometry.Flat g] (F T : Y.IdealSheafData)
    [QuasiCompact (w222195 F T)]
    [QuasiCompact (w222195 (F.comap g) (T.comap g))]
    (U : Y.affineOpens) (V : Y'.affineOpens)
    (e : (V : Y'.Opens) ≤ (TopologicalSpace.Opens.map g.base).obj (U : Y.Opens))
    (t : Γ(Y, U.1)) (ht : F.ideal U = Ideal.span {t}) :
    ((v243604 F T).comap g).ideal V = (v243604 (F.comap g) (T.comap g)).ideal V := by
  let _ : Algebra Γ(Y, U.1) Γ(Y', V.1) := (CommRingCat.Hom.hom (g.appLE U.1 V.1 e)).toAlgebra
  have halg : algebraMap Γ(Y, U.1) Γ(Y', V.1) = CommRingCat.Hom.hom (g.appLE U.1 V.1 e) := rfl
  have : Module.Flat Γ(Y, U.1) Γ(Y', V.1) :=
    (inferInstance : AlgebraicGeometry.Flat g).1 U.2 V.2 e
  have h1 : ((v243604 F T).comap g).ideal V
      = Ideal.map (algebraMap Γ(Y, U.1) Γ(Y', V.1)) ((v243604 F T).ideal U) := by
    rw [halg]
    exact Scheme.IdealSheafData.w513275 _ g U V e
  have h3 : (T.comap g).ideal V
      = Ideal.map (algebraMap Γ(Y, U.1) Γ(Y', V.1)) (T.ideal U) := by
    rw [halg]
    exact Scheme.IdealSheafData.w513275 _ g U V e
  have h2 : (v243604 F T).ideal U = w991872 (T.ideal U) t := by
    ext w
    rw [w286606]
    exact w535150 F T U t ht w
  have h4 : (F.comap g).ideal V = Ideal.span {algebraMap Γ(Y, U.1) Γ(Y', V.1) t} := by
    rw [halg]
    have hh := Scheme.IdealSheafData.w214996 F g U V e {t} ht
    simpa using hh
  have h5 : (v243604 (F.comap g) (T.comap g)).ideal V
      = w991872 ((T.comap g).ideal V) (algebraMap Γ(Y, U.1) Γ(Y', V.1) t) := by
    ext w
    rw [w286606]
    exact w535150 (F.comap g) (T.comap g) V _ h4 w
  rw [h1, h2, h5, h3]
  exact w551741 (T.ideal U) t

theorem w140157 {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [AlgebraicGeometry.Flat g] (F T : Y.IdealSheafData) (hF : w700544 F)
    [QuasiCompact (w222195 F T)]
    [QuasiCompact (w222195 (F.comap g) (T.comap g))] :
    (v243604 F T).comap g = v243604 (F.comap g) (T.comap g) := by
  classical
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  refine w588760 _ _ V
    {f : Γ(Y', V.1) | ∃ (U : Y.affineOpens) (t : Γ(Y, U.1)), F.ideal U = Ideal.span {t} ∧
      Y'.basicOpen f ≤ (TopologicalSpace.Opens.map g.base).obj U.1} ?_ ?_
  · refine w902080 V.1 V.2 _ ?_
    intro y hy
    obtain ⟨U, t, w612980, -, ht⟩ := hF (g.base y)
    obtain ⟨f, hf1, hf2⟩ := IsAffineOpen.exists_basicOpen_le V.2
      (⟨y, ⟨hy, w612980⟩⟩ : (V.1 ⊓ (TopologicalSpace.Opens.map g.base).obj U.1 : Y'.Opens)) hy
    exact ⟨f, ⟨U, t, ht, le_trans hf1 inf_le_right⟩, hf2⟩
  · rintro f ⟨U, t, ht, hle⟩
    exact w243299 g F T U (Y'.affineBasicOpen f) hle t ht

theorem w310925 {X X₁ X' X₁' : Scheme.{u}}
    (π : X₁ ⟶ X) (g : X' ⟶ X) (π' : X₁' ⟶ X') (g₁ : X₁' ⟶ X₁)
    [AlgebraicGeometry.Flat g]
    (hsq : IsPullback g₁ π' π g)
    (Z D : X.IdealSheafData) (hπ : w718279 π Z)
    [QuasiCompact (w547425 π Z D)]
    [QuasiCompact (w547425 π' (Z.comap g) (D.comap g))] :
    (w138317 π Z D).comap g₁ = w138317 π' (Z.comap g) (D.comap g) := by
  have w512847 : (Z.comap π).comap g₁ = (Z.comap g).comap π' := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq.w, Scheme.IdealSheafData.comap_comp]
  have hD : (D.comap π).comap g₁ = (D.comap g).comap π' := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq.w, Scheme.IdealSheafData.comap_comp]
  have : AlgebraicGeometry.Flat g₁ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Flat)
      hsq.flip inferInstance
  have w674330 : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (w547425 π Z D))
  have w399631 : QuasiCompact (w222195 ((Z.comap π).comap g₁) ((D.comap π).comap g₁)) := by
    rw [w512847, hD]
    exact inferInstanceAs (QuasiCompact (w547425 π' (Z.comap g) (D.comap g)))
  have h := w140157 g₁ (Z.comap π) (D.comap π) hπ.1
  simp only [w024923]
  rw [h, w512847, hD]

theorem w711354 {X X₁ X' X₁' : Scheme.{u}}
    (π : X₁ ⟶ X) (g : X' ⟶ X) (π' : X₁' ⟶ X') (g₁ : X₁' ⟶ X₁)
    [AlgebraicGeometry.Flat g] [IsLocallyNoetherian X₁] [IsLocallyNoetherian X₁']
    (hsq : IsPullback g₁ π' π g)
    (Z D : X.IdealSheafData) (hπ : w718279 π Z) :
    (w138317 π Z D).comap g₁ = w138317 π' (Z.comap g) (D.comap g) := by
  have := w947660.w440212 π Z D
  have := w947660.w440212 π' (Z.comap g) (D.comap g)
  exact w310925 π g π' g₁ hsq Z D hπ

end w947660
