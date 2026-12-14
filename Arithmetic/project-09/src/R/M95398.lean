import Mathlib
import R.M03138
import R.M86799
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M51147
import R.M97060
import R.M32175
import R.M33473
import R.M26590
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w382946 {X₁ : Scheme.{u}} {k₁ : Type u} [Field k₁]
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {U₁ : X₁.Opens} {m₁ : ℕ}
    [Algebra k₁ Γ(X₁, U₁)]
    (hk : algebraMap k₁ Γ(X₁, U₁) = w966520 k₁ p₁ U₁)
    (hU : IsAffineOpen U₁) (c : w624375 p₁ U₁ m₁) :
    Algebra.FormallySmooth k₁ Γ(X₁, U₁) := by
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) := c.algebra
  have instT : IsScalarTower k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [hk, MvPolynomial.algebraMap_eq]
      exact (c.w909018 a).symm
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    c.w808649 hU
  exact Algebra.FormallySmooth.comp k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁)

private theorem w654791 {Y : Scheme.{u}} {V₁ W₁ : Y.Opens} (h : W₁ ≤ V₁) :
    Scheme.Hom.appTop (Y.homOfLE h) ≫ W₁.topIso.hom =
      V₁.topIso.hom ≫ Y.presheaf.map (homOfLE h).op := by
  have w963259 : ∀ {A B : (Y.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B),
      Y.presheaf.map g₁ = Y.presheaf.map g₂ := fun g₁ g₂ =>
    AlgebraicGeometry.Scheme.w870747 ..
  simp
  exact (Y.presheaf.map_comp _ _).symm.trans
    ((w963259 _ _).trans (Y.presheaf.map_comp _ _))

private theorem w762978 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (h : w360251 I U = ⊤) {y : Y} (hyU : y ∈ U) : y ∉ I.support := by
  intro hy
  have h1 : (⟨y, hyU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hy
  rw [← w830706, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨y, hyU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

private theorem w375910 {R : Type*} [CommRing R] {y z : R}
    (hy : y ∈ nonZeroDivisors R) (w217862 : Ideal.span {z} = Ideal.span {y}) :
    ∃ u : R, IsUnit u ∧ z = u * y := by
  have hz : z ∈ Ideal.span {y} := by
    rw [← w217862]
    exact Ideal.mem_span_singleton_self z
  have hy' : y ∈ Ideal.span {z} := by
    rw [w217862]
    exact Ideal.mem_span_singleton_self y
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy'
  have hsub : (b * u - 1) * y = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hu, hb, sub_self]
  have w651705 : ∀ w : R, w * y = 0 → w = 0 := (mem_nonZeroDivisors_iff.mp hy).2
  have h1 : b * u - 1 = 0 := w651705 _ hsub
  have h2 : b * u = 1 := by
    rw [sub_eq_zero] at h1
    exact h1
  have h3 : u * b = 1 := by
    rw [mul_comm]
    exact h2
  exact ⟨u, ⟨⟨u, b, h3, h2⟩, rfl⟩, hu.symm⟩

private theorem w638773 {ι₀ : Type*} [Fintype ι₀]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι₀ R M) (cc : ι₀ → R) (i : ι₀) :
    b.repr (∑ j : ι₀, cc j • b j) i = cc i := by
  rw [Module.Basis.repr_sum_self]

private theorem w688272 (k₀ : Type*) [CommRing k₀] (ι₀ : Type*) [Fintype ι₀]
    [DecidableEq ι₀] (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k₀ S] [Algebra k₀ S'] [Algebra (MvPolynomial ι₀ k₀) S]
    [Algebra (MvPolynomial ι₀ k₀) S'] [Algebra S S']
    [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S] [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S']
    [IsScalarTower k₀ S S'] [IsScalarTower (MvPolynomial ι₀ k₀) S S']
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S]
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S']
    (ω : KaehlerDifferential k₀ S) (i : ι₀) :
    (w165449.v928173 k₀ ι₀ S').repr (KaehlerDifferential.map k₀ k₀ S S' ω) i
      = algebraMap S S' ((w165449.v928173 k₀ ι₀ S).repr ω i) := by
  have hb : ∀ j : ι₀,
      KaehlerDifferential.map k₀ k₀ S S' (w165449.v928173 k₀ ι₀ S j)
        = w165449.v928173 k₀ ι₀ S' j := by
    intro j
    simp only [w165449.w554027, KaehlerDifferential.map_D,
      w165449.w489755]
  have hω : ω = ∑ j : ι₀, (w165449.v928173 k₀ ι₀ S).repr ω j •
      w165449.v928173 k₀ ι₀ S j :=
    ((w165449.v928173 k₀ ι₀ S).sum_repr ω).symm
  have key : KaehlerDifferential.map k₀ k₀ S S' ω
      = ∑ j : ι₀, algebraMap S S' ((w165449.v928173 k₀ ι₀ S).repr ω j) •
        w165449.v928173 k₀ ι₀ S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((w165449.v928173 k₀ ι₀ S).repr ω j)
      (w165449.v928173 k₀ ι₀ S' j)
  rw [key]
  exact w638773 (w165449.v928173 k₀ ι₀ S')
    (fun j => algebraMap S S' ((w165449.v928173 k₀ ι₀ S).repr ω j)) i

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  [AlgebraicGeometry.Smooth p] {V : X.Opens} {n : ℕ}

theorem w147044 (hV : IsAffineOpen V)
    (c : w624375 p V n) (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := w574930 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.w808649 hV
    IsUnit ((w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) →
      ∃ c' : w624375 p V n, ∀ j : Fin n, c'.v724479 j = w (ULift.up j) := by
  intro w090100
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  have hk : algebraMap k Γ(X, V) = w966520 k p V := w689981 k p V
  have w202673 : Algebra.FormallySmooth k Γ(X, V) := w382946 hk hV c
  have w557112 : IsUnit ((w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := w090100
  obtain ⟨f, hfC, hfX, w579536⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, V),
        (∀ a : k, f (MvPolynomial.C a) = w966520 k p V a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k) w).toRingHom, fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval w (MvPolynomial.C a) = w966520 k p V a
      rw [MvPolynomial.aeval_C, hk]
    · show MvPolynomial.aeval w (MvPolynomial.X i) = w i
      rw [MvPolynomial.aeval_X]
    · exact w165449.w646281
        (w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)) w w557112
  exact w290603 p hV w f hfC hfX
    (w460819 p hV f hfC w579536)

theorem w998902
    (hV : IsAffineOpen V) (c : w624375 p V n) {x : X} (hx : x ∈ V)
    (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := w574930 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.w808649 hV
    ((w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (w527709 : V' ≤ V) (_ : x ∈ V')
        (c' : w624375 p V' n),
        ∀ j : Fin n,
          c'.v724479 j = (X.presheaf.map (homOfLE w527709).op).hom (w (ULift.up j)) := by
  intro hg0
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  obtain ⟨g, hgd⟩ : ∃ g : Γ(X, V),
      g = (w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i) := ⟨_, rfl⟩
  have hg : g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hgd]
    exact hg0
  have hle : X.basicOpen g ≤ V := X.basicOpen_le g
  have w134342 : IsAffineOpen (X.basicOpen g) := hV.basicOpen g
  have hxg : x ∈ X.basicOpen g := w438598 hV hx g hg
  let w241287 : Algebra k Γ(X, X.basicOpen g) := w574930 k p (X.basicOpen g)
  let w595158 : Algebra Γ(X, V) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, X.basicOpen g) z =
        (X.presheaf.map (homOfLE hle).op).hom z := fun _ => rfl
  have w796629 : IsScalarTower k Γ(X, V) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (w947660.w397973 k p hle a).symm
  have w462399 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hV.isLocalization_basicOpen g
  have hunit : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen g)
      ((w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i))) := by
    rw [← hgd]
    exact IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  obtain ⟨e, he⟩ := w792133 (k := k)
    (S' := Γ(X, X.basicOpen g)) (Submonoid.powers g) w hunit
  have w202673 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    w382946 (w689981 k p (X.basicOpen g)) w134342
      (c.v243971 hle)
  obtain ⟨f, hfC, hfX, w579536⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen g),
        (∀ a : k, f (MvPolynomial.C a) = w966520 k p (X.basicOpen g) a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) =
          algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen g) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k)
      (fun i : ULift.{u} (Fin n) =>
        algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))).toRingHom,
      fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.C a) = w966520 k p (X.basicOpen g) a
      rw [MvPolynomial.aeval_C, w689981 k p (X.basicOpen g)]
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.X i) = algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)
      rw [MvPolynomial.aeval_X]
    · exact w165449.w646281 e
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) he
  obtain ⟨c', hc'⟩ := w290603 p w134342
    (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) f hfC hfX
    (w460819 p w134342 f hfC w579536)
  exact ⟨X.basicOpen g, w134342, hle, hxg, c', fun j => (hc' j).trans (halg _)⟩

theorem w724825 (hV : IsAffineOpen V) (c : w624375 p V n)
    (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : w624375 p V n,
      c'.v724479 j₂ = c.v724479 j₂ + w966520 k p V t * c.v724479 j₁ ∧
        ∀ j : Fin n, j ≠ j₂ → c'.v724479 j = c.v724479 j := by
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  have hk : algebraMap k Γ(X, V) = w966520 k p V := w689981 k p V
  have w652731 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.w501774 :=
    c.w163235
  have w721131 : ∀ j : Fin n,
      w165449.v724479 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.v724479 j :=
    fun j => c.w603858 j
  have h1 : w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.v724479 j₂) = 1 := by
    rw [← w721131 j₂]
    exact w165449.w486789 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
  have h2 : w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.v724479 j₁) = 0 := by
    rw [← w721131 j₁]
    refine w165449.w484034 k (ULift.{u} (Fin n)) Γ(X, V)
      (ULift.up j₂) (ULift.up j₁) ?_
    intro hcon
    exact hj (congrArg ULift.down hcon).symm
  have h3 : w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (w966520 k p V t) = 0 := by
    rw [← hk]
    simp
  have hpd : w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.v724479 j₂ + w966520 k p V t * c.v724479 j₁) = 1 := by
    simp [Derivation.leibniz, h1, h2, h3]
  obtain ⟨w, w192477, w281603, w450438⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₂) = c.v724479 j₂ + w966520 k p V t * c.v724479 j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → w (ULift.up j) = c.v724479 j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₂)
          (KaehlerDifferential.D k Γ(X, V)
            (c.v724479 j₂ + w966520 k p V t * c.v724479 j₁)) := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.v724479 i.down) (ULift.up j₂)
      (c.v724479 j₂ + w966520 k p V t * c.v724479 j₁), ?_, fun j w717114 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₂ => w717114 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₂
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (w020707 c hk w652731 i.down).symm
  have w557112 : IsUnit ((w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := by
    rw [w450438, w377297, ← w165449.w329764, hpd]
    exact isUnit_one
  obtain ⟨c', hc'⟩ := w147044 hV c w w557112
  refine ⟨c', ?_, fun j w717114 => ?_⟩
  · rw [hc' j₂, w192477]
  · rw [hc' j, w281603 j w717114]

theorem w441197
    (hV : IsAffineOpen V) (c : w624375 p V n) {x : X} (hx : x ∈ V) (j₁ : Fin n)
    (x' : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := w574930 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.w808649 hV
    w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (w527709 : V' ≤ V) (_ : x ∈ V')
        (c' : w624375 p V' n),
        c'.v724479 j₁ = (X.presheaf.map (homOfLE w527709).op).hom x' ∧
          ∀ j : Fin n, j ≠ j₁ →
            c'.v724479 j = (X.presheaf.map (homOfLE w527709).op).hom (c.v724479 j) := by
  intro w416390
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  have hpd : w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := w416390
  have hk : algebraMap k Γ(X, V) = w966520 k p V := w689981 k p V
  have w652731 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.w501774 :=
    c.w163235
  obtain ⟨w, w192477, w281603, w450438⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₁) = x' ∧
      (∀ j : Fin n, j ≠ j₁ → w (ULift.up j) = c.v724479 j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₁) (KaehlerDifferential.D k Γ(X, V) x') := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.v724479 i.down) (ULift.up j₁) x',
      ?_, fun j w717114 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₁ => w717114 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₁
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (w020707 c hk w652731 i.down).symm
  have w557112 : ((w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [w450438, w377297, ← w165449.w329764]
    exact hpd
  obtain ⟨V', w342551, hle, w074868, c', hc'⟩ :=
    w998902 hV c hx w w557112
  refine ⟨V', w342551, hle, w074868, c', ?_, fun j w717114 => ?_⟩
  · rw [hc' j₁, w192477]
  · rw [hc' j, w281603 j w717114]

def w666417 (hV : IsAffineOpen V) (c : w624375 p V n) (j : Fin n)
    (f : Γ(X, V)) : Γ(X, V) :=
  letI w741196 : Algebra k Γ(X, V) := w574930 k p V
  letI w304453 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  haveI w368227 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  haveI w510870 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f

omit [AlgebraicGeometry.Smooth p] in
theorem w715170 (hV : IsAffineOpen V) (c : w624375 p V n) (j : Fin n)
    (f : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := w574930 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.w808649 hV
    w666417 hV c j f =
      w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f :=
  rfl

private theorem w192630 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ι → Derivation R A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      simp [ih]

omit [AlgebraicGeometry.Smooth p] in
private theorem w574813 {W : X.Opens} (hW : IsAffineOpen W) {n₁ n₂ : ℕ}
    (c₁ : w624375 p W n₁) (c₂ : w624375 p W n₂) (j : Fin n₂) (f : Γ(X, W)) :
    w666417 hW c₂ j f =
      ∑ i : Fin n₁, w666417 hW c₂ j (c₁.v724479 i) * w666417 hW c₁ i f := by
  classical
  let w238239 : Algebra k Γ(X, W) := w574930 k p W
  obtain ⟨D, hD⟩ : ∃ D : Derivation k Γ(X, W) Γ(X, W),
      ∀ z : Γ(X, W), D z = w666417 hW c₂ j z := by
    let w365488 : Algebra (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) := c₂.algebra
    have w362099 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.v648322
    have w771950 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.w808649 hW
    exact ⟨w165449.w175951 k (ULift.{u} (Fin n₂)) Γ(X, W) (ULift.up j),
      fun _ => rfl⟩
  let w570788 : Algebra (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) := c₁.algebra
  have w727162 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.v648322
  have w100687 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.w808649 hW
  have w721131 : ∀ i : ULift.{u} (Fin n₁),
      w165449.v724479 k (ULift.{u} (Fin n₁)) Γ(X, W) i = c₁.v724479 i.down := by
    rintro ⟨i⟩
    exact c₁.w603858 i
  have hpd : ∀ i : ULift.{u} (Fin n₁),
      w165449.w175951 k (ULift.{u} (Fin n₁)) Γ(X, W) i f =
        w666417 hW c₁ i.down f := by
    rintro ⟨i⟩
    rfl
  have hsum := w165449.w128283 k (ULift.{u} (Fin n₁)) Γ(X, W) D
  have happ : D f = ∑ i : ULift.{u} (Fin n₁),
      D (w165449.v724479 k (ULift.{u} (Fin n₁)) Γ(X, W) i) *
        w165449.w175951 k (ULift.{u} (Fin n₁)) Γ(X, W) i f := by
    conv_lhs => rw [hsum]
    rw [w192630]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hbij : Function.Bijective (fun i : ULift.{u} (Fin n₁) => i.down) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up hab
    · intro b
      exact ⟨ULift.up b, rfl⟩
  rw [← hD f, happ]
  refine Fintype.sum_bijective (fun i : ULift.{u} (Fin n₁) => i.down) hbij _ _ ?_
  intro i
  rw [w721131 i, hpd i, hD]

omit [AlgebraicGeometry.Smooth p] in
private theorem w579985 (hV : IsAffineOpen V) (c : w624375 p V n)
    (j : Fin n) : w666417 hV c j (c.v724479 j) = 1 := by
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  have w721131 : w165449.v724479 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.v724479 j :=
    c.w603858 j
  show w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.v724479 j) = 1
  rw [← w721131]
  exact w165449.w486789 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)

omit [AlgebraicGeometry.Smooth p] in
private theorem w574094 (hV : IsAffineOpen V) (c : w624375 p V n)
    (j i : Fin n) (h : j ≠ i) : w666417 hV c j (c.v724479 i) = 0 := by
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  have w721131 : w165449.v724479 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up i) = c.v724479 i :=
    c.w603858 i
  show w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.v724479 i) = 0
  rw [← w721131]
  refine w165449.w484034 k (ULift.{u} (Fin n)) Γ(X, V)
    (ULift.up j) (ULift.up i) ?_
  intro hcon
  exact h (congrArg ULift.down hcon)

omit [AlgebraicGeometry.Smooth p] in
private theorem w181288 (hV : IsAffineOpen V) (c : w624375 p V n)
    (j i : Fin n) :
    w666417 hV c j (c.v724479 i) = if i = j then (1 : Γ(X, V)) else 0 := by
  by_cases h : i = j
  · rw [if_pos h, ← h]
    exact w579985 hV c i
  · rw [if_neg h]
    exact w574094 hV c j i (fun hc => h hc.symm)

omit [AlgebraicGeometry.Smooth p] in
private theorem w868692 (hV : IsAffineOpen V) (c : w624375 p V n)
    (j : Fin n) (a b : Γ(X, V)) (t : k) :
    w666417 hV c j (a + w966520 k p V t * b) =
      w666417 hV c j a + w966520 k p V t * w666417 hV c j b := by
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  have hk : algebraMap k Γ(X, V) = w966520 k p V := w689981 k p V
  have h3 : w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (w966520 k p V t) = 0 := by
    rw [← hk]
    simp
  show w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (a + w966520 k p V t * b)
    = w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
      + w966520 k p V t *
        w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
  simp [Derivation.leibniz, h3]

omit [AlgebraicGeometry.Smooth p] in
private theorem w609440 (hV : IsAffineOpen V) (c : w624375 p V n) (j : Fin n)
    (a b : Γ(X, V)) :
    w666417 hV c j (a * b) =
      a * w666417 hV c j b + b * w666417 hV c j a := by
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  show w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (a * b)
    = a * w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
      + b * w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

omit [AlgebraicGeometry.Smooth p] in
private theorem w058345 (hV : IsAffineOpen V)
    (c c' : w624375 p V n) (j : Fin n) (f : Γ(X, V)) :
    w666417 hV c' j f =
      ∑ i : Fin n, w666417 hV c' j (c.v724479 i) * w666417 hV c i f :=
  w574813 hV c c' j f

theorem w638518 (hV : IsAffineOpen V)
    (c : w624375 p V n) (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : w624375 p V n,
      c'.v724479 j₂ = c.v724479 j₂ + w966520 k p V t * c.v724479 j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → c'.v724479 j = c.v724479 j) ∧
      (∀ f : Γ(X, V),
        w666417 hV c' j₁ f =
          w666417 hV c j₁ f -
            w966520 k p V t * w666417 hV c j₂ f) ∧
      (∀ (j : Fin n) (f : Γ(X, V)), j ≠ j₁ →
        w666417 hV c' j f = w666417 hV c j f) := by
  classical
  obtain ⟨c', h1, h2⟩ := w724825 hV c j₁ j₂ hj t
  have hc1 : c'.v724479 j₁ = c.v724479 j₁ := h2 j₁ hj
  have hB : ∀ j : Fin n, w666417 hV c' j (c.v724479 j₂) =
      w666417 hV c' j (c'.v724479 j₂) -
        w966520 k p V t * w666417 hV c' j (c.v724479 j₁) := by
    intro j
    have happ : w666417 hV c' j (c'.v724479 j₂) =
        w666417 hV c' j (c.v724479 j₂) +
          w966520 k p V t * w666417 hV c' j (c.v724479 j₁) := by
      rw [h1]
      exact w868692 hV c' j (c.v724479 j₂) (c.v724479 j₁) t
    exact eq_sub_of_add_eq happ.symm
  have hgen : ∀ j i : Fin n, w666417 hV c' j (c.v724479 i) =
      (if i = j then (1 : Γ(X, V)) else 0) -
        (if i = j₂ then (if j = j₁ then w966520 k p V t else 0) else 0) := by
    intro j i
    by_cases hi : i = j₂
    · rw [hi, hB j, ← hc1, w181288 hV c' j j₂, w181288 hV c' j j₁]
      by_cases w610183 : j = j₁
      · simp [w610183]
      · simp [w610183, Ne.symm w610183]
    · rw [← h2 i hi, w181288 hV c' j i, if_neg hi, sub_zero]
  refine ⟨c', h1, h2, ?_, ?_⟩
  · intro f
    rw [w058345 hV c c' j₁ f]
    have w220495 : ∀ i : Fin n,
        w666417 hV c' j₁ (c.v724479 i) * w666417 hV c i f =
          (if i = j₁ then w666417 hV c j₁ f else 0) +
            (if i = j₂ then
              -(w966520 k p V t * w666417 hV c j₂ f) else 0) := by
      intro i
      rw [hgen j₁ i]
      by_cases hi1 : i = j₁
      · simp [hi1, hj]
      · by_cases w264240 : i = j₂
        · simp [w264240, Ne.symm hj]
        · simp [hi1, w264240]
    simp only [w220495]
    simp [Finset.sum_add_distrib, sub_eq_add_neg]
  · intro j f w717114
    rw [w058345 hV c c' j f]
    have w220495 : ∀ i : Fin n,
        w666417 hV c' j (c.v724479 i) * w666417 hV c i f =
          (if i = j then w666417 hV c j f else 0) := by
      intro i
      rw [hgen j i, if_neg w717114, ite_self, sub_zero]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi]
    simp only [w220495]
    simp

omit [AlgebraicGeometry.Smooth p] in
private theorem w686009 (c : w624375 p V n) {W : X.Opens}
    (hWV : W ≤ V) :
    (c.v243971 hWV).w501774 =
      ((X.presheaf.map (homOfLE hWV).op).hom).comp c.w501774 := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, w624375.w909018, w624375.w909018,
      w947660.w397973]
  · obtain ⟨i⟩ := i
    rw [RingHom.comp_apply, w624375.w162317, w624375.w162317]
    exact w947660.w624375.w415454 c hWV i

omit [AlgebraicGeometry.Smooth p] in
private theorem w861317 (hV : IsAffineOpen V) (c : w624375 p V n)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (j : Fin n) (f : Γ(X, V)) :
    (X.presheaf.map (homOfLE hWV).op).hom (w666417 hV c j f)
      = w666417 hW (c.v243971 hWV) j
          ((X.presheaf.map (homOfLE hWV).op).hom f) := by
  let w291782 : Algebra k Γ(X, V) := w574930 k p V
  let w845096 : Algebra k Γ(X, W) := w574930 k p W
  let w203202 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  let w650327 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.v243971 hWV).algebra
  let w660448 : Algebra Γ(X, V) Γ(X, W) :=
    (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  have w660553 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.v648322
  have w126652 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.v243971 hWV).v648322
  have w430845 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.w808649 hV
  have w934648 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.v243971 hWV).w808649 hW
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, W) z = (X.presheaf.map (homOfLE hWV).op).hom z := fun _ => rfl
  have w883374 : IsScalarTower k Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (w947660.w397973 k p hWV a).symm
  have w281500 : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [halg]
      show (c.v243971 hWV).w501774 z
        = (X.presheaf.map (homOfLE hWV).op).hom (c.w501774 z)
      rw [w686009 c hWV]
      rfl
  have key : algebraMap Γ(X, V) Γ(X, W)
      ((w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j))
      = (w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) (algebraMap Γ(X, V) Γ(X, W) f)) (ULift.up j) := by
    rw [← KaehlerDifferential.map_D k k Γ(X, V) Γ(X, W)]
    exact (w688272 k (ULift.{u} (Fin n)) Γ(X, V) Γ(X, W)
      (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j)).symm
  have hl : w666417 hV c j f
      = (w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j) := rfl
  have hr : w666417 hW (c.v243971 hWV) j
      ((X.presheaf.map (homOfLE hWV).op).hom f)
      = (w165449.v928173 k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) ((X.presheaf.map (homOfLE hWV).op).hom f))
        (ULift.up j) := rfl
  rw [hl, hr, ← halg]
  exact key

private theorem w282779 {V₁ W₁ : X.Opens} (hV₁ : IsAffineOpen V₁)
    (hW₁ : IsAffineOpen W₁) (hle : W₁ ≤ V₁) {y : X} (hyV : y ∈ V₁) (w072924 : y ∈ W₁)
    (f : Γ(X, V₁)) (hf : f ∈ (hV₁.primeIdealOf ⟨y, hyV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom f ∈ (hW₁.primeIdealOf ⟨y, w072924⟩).asIdeal := by
  by_contra hcon
  have h1 : y ∈ X.basicOpen ((X.presheaf.map (homOfLE hle).op).hom f) :=
    w438598 hW₁ w072924 _ hcon
  have w732136 : (X.presheaf.germ W₁ y w072924).hom ((X.presheaf.map (homOfLE hle).op).hom f)
      = (X.presheaf.germ V₁ y hyV).hom f := by
    simp
  have h2 : y ∈ X.basicOpen f := by
    rw [X.mem_basicOpen f y hyV, ← w732136]
    exact (X.mem_basicOpen _ y w072924).mp h1
  exact w578586 hV₁ hyV f hf h2

omit [AlgebraicGeometry.Smooth p] in
theorem w120001
    (hV : IsAffineOpen V) (c : w624375 p V n) {x : X} (hx : x ∈ V)
    (N : List X.IdealSheafData) (γ : ℕ → Option (Fin n)) (H : X.IdealSheafData)
    (g : Γ(X, V)) (hγ : w732501 c γ N) (w065814 : w032451 γ N.length)
    (w937731 : w914489 p (H :: N) x) (hg : H.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hxH : x ∈ H.support)
    (w254376 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n,
      γ i = some j → x ∈ (N[i]'hi).support) :
    letI : Algebra k Γ(X, V) := w574930 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.v648322
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.w808649 hV
    ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) g ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  classical
  show ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      w666417 hV c j g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  by_contra hcon
  have w264725 : ∀ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) →
      w666417 hV c j g ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    by_contra hm
    exact hcon ⟨j, hj, hm⟩
  obtain ⟨U, hxU, m, c₂, w960499, hainj, w221168, w189300⟩ := w937731.w196662
  have hlen0 : 0 < (H :: N).length := by
    rw [List.length_cons]
    omega
  have w271965 : (H :: N)[0]'hlen0 = H := rfl
  obtain ⟨t, hat⟩ : ∃ t : Fin m, w960499 0 = some t := by
    rcases w808703 : w960499 0 with _ | t
    · exfalso
      have htop : w360251 ((H :: N)[0]'hlen0) U = ⊤ := w221168 0 hlen0 w808703
      rw [w271965] at htop
      exact (w762978 H htop hxU) hxH
    · exact ⟨t, rfl⟩
  have w107961 : w360251 H U = c₂.w230504 {t} := by
    have h1 := w189300 0 hlen0 t hat
    rwa [w271965] at h1
  have w761626 : x ∈ (U ⊓ V : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨w213160, w629820, w059769⟩ := hV.exists_basicOpen_le (⟨x, w761626⟩ : (U ⊓ V : X.Opens)) hx
  obtain ⟨W, w799750, hWV, hWU, hxW⟩ :
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ W ≤ U ∧ x ∈ W :=
    ⟨X.basicOpen w213160, hV.basicOpen w213160, X.basicOpen_le w213160,
      le_trans w629820 inf_le_left, w059769⟩
  have w520568 : w360251 H W = (c₂.v243971 hWU).w230504 {t} :=
    w575961 hWU c₂ H {t} w107961
  have w419767 : H.ideal ⟨W, w799750⟩ = Ideal.span {(c₂.v243971 hWU).v724479 t} := by
    have h1 := (c₂.v243971 hWU).w301477 w799750 H {t} w520568
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have w198414 : H.ideal ⟨W, w799750⟩
      = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom g} := by
    have h1 := w483822 H hV w799750 hWV {g} hg
    rwa [Set.image_singleton] at h1
  obtain ⟨u, hu, hgu⟩ := w375910
    (w224341 w799750 (c₂.v243971 hWU) t) (w198414.symm.trans w419767)
  have w415551 : (c₂.v243971 hWU).v724479 t ∈ (w799750.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    refine w644406 H w799750 hxW hxH ?_
    rw [w419767]
    exact Ideal.mem_span_singleton_self _
  have w980400 : ∀ j : Fin n, (∃ i : ℕ, i < N.length ∧ γ i = some j) →
      w666417 w799750 (c₂.v243971 hWU) t ((c.v243971 hWV).v724479 j) ∈
        (w799750.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rintro j ⟨i, hi, w183926⟩
    have w788802 : w360251 (N[i]'hi) V = c.w230504 {j} := (hγ i hi).2 j w183926
    have w493987 : w360251 (N[i]'hi) W = (c.v243971 hWV).w230504 {j} :=
      w575961 hWV c (N[i]'hi) {j} w788802
    have w621952 : (N[i]'hi).ideal ⟨W, w799750⟩
        = Ideal.span {(c.v243971 hWV).v724479 j} := by
      have h1 := (c.v243971 hWV).w301477 w799750 (N[i]'hi) {j} w493987
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    have w230623 : i + 1 < (H :: N).length := by
      rw [List.length_cons]
      omega
    have w188851 : (H :: N)[i + 1]'w230623 = N[i]'hi := rfl
    obtain ⟨s, w994966⟩ : ∃ s : Fin m, w960499 (i + 1) = some s := by
      rcases w808703 : w960499 (i + 1) with _ | s
      · exfalso
        have htop := w221168 (i + 1) w230623 w808703
        rw [w188851] at htop
        exact (w762978 (N[i]'hi) htop hxU) (w254376 i hi j w183926)
      · exact ⟨s, rfl⟩
    have hst : s ≠ t := by
      intro heq
      have h0 : (0 : ℕ) = i + 1 :=
        hainj 0 hlen0 (i + 1) w230623 t hat (by rw [w994966, heq])
      omega
    have w679236 : w360251 (N[i]'hi) U = c₂.w230504 {s} := by
      have h1 := w189300 (i + 1) w230623 s w994966
      rwa [w188851] at h1
    have w071416 : w360251 (N[i]'hi) W = (c₂.v243971 hWU).w230504 {s} :=
      w575961 hWU c₂ (N[i]'hi) {s} w679236
    have w219165 : (N[i]'hi).ideal ⟨W, w799750⟩
        = Ideal.span {(c₂.v243971 hWU).v724479 s} := by
      have h1 := (c₂.v243971 hWU).w301477 w799750 (N[i]'hi) {s} w071416
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    obtain ⟨v, _, w361038⟩ := w375910
      (w224341 w799750 (c₂.v243971 hWU) s) (w621952.symm.trans w219165)
    have hsq : (c₂.v243971 hWU).v724479 s ∈ (w799750.primeIdealOf ⟨x, hxW⟩).asIdeal := by
      refine w644406 (N[i]'hi) w799750 hxW (w254376 i hi j w183926) ?_
      rw [w219165]
      exact Ideal.mem_span_singleton_self _
    rw [w361038, w609440,
      w574094 w799750 (c₂.v243971 hWU) t s (Ne.symm hst),
      mul_zero, zero_add]
    exact Ideal.mul_mem_right _ _ hsq
  have w275956 := w574813 w799750 (c.v243971 hWV) (c₂.v243971 hWU) t
    ((X.presheaf.map (homOfLE hWV).op).hom g)
  have hsum : w666417 w799750 (c₂.v243971 hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      ∈ (w799750.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rw [w275956]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases w833458 : ∃ l : ℕ, l < N.length ∧ γ l = some i
    · exact Ideal.mul_mem_right _ _ (w980400 i w833458)
    · refine Ideal.mul_mem_left _ _ ?_
      have w771065 : ∀ l : ℕ, l < N.length → γ l ≠ some i := by
        intro l hl w606127
        exact w833458 ⟨l, hl, w606127⟩
      have h1 := w264725 i w771065
      have h2 := w282779 hV w799750 hWV hx hxW _ h1
      rw [w861317 hV c w799750 hWV i g] at h2
      exact h2
  have hgt : w666417 w799750 (c₂.v243971 hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      = u * 1 + (c₂.v243971 hWU).v724479 t *
        w666417 w799750 (c₂.v243971 hWU) t u := by
    rw [hgu, w609440, w579985]
  rw [hgt] at hsum
  have w708448 : u ∈ (w799750.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have h2 : (c₂.v243971 hWU).v724479 t *
        w666417 w799750 (c₂.v243971 hWU) t u
        ∈ (w799750.primeIdealOf ⟨x, hxW⟩).asIdeal := Ideal.mul_mem_right _ _ w415551
    have h3 := Ideal.sub_mem _ hsum h2
    rwa [add_sub_cancel_right, mul_one] at h3
  exact (w799750.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ w708448 hu)

end w947660
