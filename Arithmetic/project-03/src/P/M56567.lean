import P.M36279
import P.M58582

noncomputable section
namespace w439130.w611278.w561494.w425612
open Dual AlgebraicGeometry NumberField w681870 w217432 v790910 w123946 MvPolynomial CategoryTheory Limits

private theorem w273630 {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem w990705 {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

section w874488
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : w595962.w874488 Y ι)
  (O : Type) [CommRing O] [Algebra O K]

private def w772165 (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem w332459 (k : ι) : w807688.w756521 (w772165 c k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private def w252018 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((w772165 c k).comp (algebraMap O K)) (c.ratio k)

omit [CommRing R] in
private theorem w463656 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    w807688.w756521 (a.comp b) = w807688.w756521 a ≫ w807688.w756521 b := by
  rw [w807688.w756521, CommRingCat.ofHom_comp, Spec.map_comp]

omit [CommRing R] in
private theorem w400927 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : w807688.w756521 a = w807688.w756521 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem w166646 {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (w807688.w756521 a ≫ (c.affine k).fromSpec) ≫ Y.hom = w807688.w756521 e) : a.comp (w772165 c k) = e :=
  w400927 (by rw [w463656, w332459, ← h, Category.assoc])

private theorem w259899 {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : w807688.w756521 a ≫ (c.affine k).fromSpec = w807688.w756521 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (w772165 c k) = b.comp (w772165 c l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, w986238⟩ := w123946.w840403.w350113 (c.affine k) a
  obtain ⟨hl, w779527⟩ := w123946.w840403.w350113 (c.affine l) b
  refine ⟨?_, w166646 c ?_, fun i => ?_⟩
  · rw [← w986238, ← w123946.w840403.w626910 hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, w463656, w332459, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← w986238, ← w986238, ← w779527]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem w838042 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (w252018 c O k p) =
      eval₂ ((a.comp (w772165 c k)).comp (algebraMap O K)) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem w944378 [IsFractionRing O K] (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ∈ nonZeroDivisors O ∧
      s * w772165 c k (algebraMap O K o) = w252018 c O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := w123946.w840403.w350113 (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (w772165 c k) (c.ratio k) := by
    have := hp _ (w772165 c k) (Over.homMk (w807688.w756521 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [w807688.w756521, ← w332459])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, o.2, ?_⟩
    rw [eval₂_C, ← map_mul, w252018, eval₂Hom_C, RingHom.comp_apply]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_mem ho ho', ?_⟩
    rw [map_add, map_mul (w252018 c O k) p', map_mul (w252018 c O k) q', ← hp, ← hq, eval₂_add]
    simp only [w252018, eval₂Hom_C, RingHom.comp_apply, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, w252018, eval₂Hom_X']
    ring

private theorem w221439 (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

variable {c O} {I : Ideal (MvPolynomial ι O)} (M : w595962.w405970 I)
  {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)} (hα : ∀ k, (α k).comp (M.w754557 k) = w252018 c O k)
include hα

private theorem w902172 (k : ι) (p : MvPolynomial ι O) : α k (M.w754557 k p) = w252018 c O k p :=
  RingHom.congr_fun (hα k) p

private theorem w121803 (k i : ι) : α k (M.w754557 k (X i)) = c.ratio k i :=
  (w902172 M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem w100445 (k : ι) (o : O) : α k (M.w754557 k (C o)) = w772165 c k (algebraMap O K o) :=
  (w902172 M hα k _).trans (eval₂Hom_C _ _ _)

private theorem w594847 [Nontrivial O] [IsFractionRing O K]
    (w441061 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.w754557 k (C o) * s = 0) (k : ι) :
    IsPullback (w807688.w756521 (α k)) ((c.affine k).fromSpec ≫ Y.hom) (M.w667821 k ≫ M.space.hom)
      (w807688.w756521 (algebraMap O K)) := by
  rw [M.w474781, ← w332459]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.w754557 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (w100445 M hα k o).symm ▸
          (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho)).map (w772165 c k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := w944378 c O k s
        exact ⟨(M.w754557 k q, ⟨_, o, ho, rfl⟩),
          (congrArg _ (w100445 M hα k o)).trans (h.trans (w902172 M hα k q).symm)⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨o, ho, e⟩ := w441061 k (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨_, o, ho, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact e⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.w754557 k).comp C)
    (w772165 c k) (RingHom.ext fun o => (w100445 M hα k o).symm) (nonZeroDivisors O))

private theorem w391214 : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = w807688.w756521 (α k) ≫ M.w667821 k := by
  refine w273630 _ (w221439 c) _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := w259899 c (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [w100445 M hα] using RingHom.congr_fun h1 (algebraMap O K o))
    fun i => by simpa [w121803 M hα] using h2 i
  rwa [w463656, w463656, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = w807688.w756521 (α k) ≫ M.w667821 k)
include hj

private theorem w754146 (k : ι) : j ⁻¹ᵁ (M.w667821 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := w221439 c x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.w667821 k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← w121803 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem w520952 [Nontrivial O] [IsFractionRing O K]
    (w441061 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.w754557 k (C o) * s = 0) :
    IsPullback j Y.hom M.space.hom (w807688.w756521 (algebraMap O K)) :=
  w990705 M.w667821 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((w754146 M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (w594847 M hα w441061)

end w874488

section Cubic
variable {O : Type} [CommRing O]

private theorem w101491 (W : WeierstrassCurve.Projective O) : W.polynomial.IsHomogeneous 3 := by
  have x := isHomogeneous_X O (0 : Fin 3)
  have y := isHomogeneous_X O (1 : Fin 3)
  have z := isHomogeneous_X O (2 : Fin 3)
  have c := fun a : O => isHomogeneous_C (Fin 3) a
  rw [WeierstrassCurve.Projective.polynomial]
  exact ((((y.pow 2).mul z).add ((((c _).mul x).mul y).mul z)).add (((c _).mul y).mul (z.pow 2))).sub
    ((((x.pow 3).add (((c _).mul (x.pow 2)).mul z)).add (((c _).mul x).mul (z.pow 2))).add ((c _).mul (z.pow 3)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem w234704 {ι : Type} {f : MvPolynomial ι O} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ p ∈ Ideal.span {f}, ∀ n, homogeneousComponent n p ∈ Ideal.span {f} :=
  fun _ => homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span _ _ fun _ hx => ⟨d, (Set.mem_singleton_iff.1 hx) ▸ hf⟩)

private def w961102 {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι : Type} (c : v209447 Y ι) : w595962.w874488 Y ι :=
  ⟨c.U, c.t, c.w255389, c.cover, c.one, c.inf, c.mul, c.gen⟩

variable {K : w870640} [Algebra O K] {A : w589644 K} {c : v209447 A.X (Fin 3)} {W : WeierstrassCurve.Projective O}

private theorem w079902 (hA : w718939 A c (map (algebraMap O K) W.polynomial)) (k : Fin 3) :
    w252018 (w961102 c) O k W.polynomial = 0 := by
  obtain ⟨hk, e⟩ := w123946.w840403.w350113 (c.w255389 k) (RingHom.id _)
  let P : w300491 A (w772165 (w961102 c) k) := Additive.ofMul (Over.homMk
    (w807688.w756521 (RingHom.id _) ≫ (c.w255389 k).fromSpec) ((Category.assoc _ _ _).trans
      ((congrArg (w807688.w756521 (RingHom.id _) ≫ ·) (w332459 (w961102 c) k).symm).trans
        ((w463656 (RingHom.id _) (w772165 (w961102 c) k)).symm.trans
          (congrArg w807688.w756521 (RingHom.id_comp _))))))
  have h1 : c.w588642 P.v207258 fun i => c.t k i :=
    ⟨k, hk, by simp only [c.one]; exact isUnit_one, fun i => by
      show c.t k i = c.t k k * _
      rw [c.one]
      exact (e _).symm.trans (one_mul _).symm⟩
  have := (hA _ (w772165 (w961102 c) k) (fun i => c.t k i) ⟨k, by simp only [c.one]; exact isUnit_one⟩).1 ⟨P, h1⟩
  exact (MvPolynomial.eval₂_map _ _ _ _).symm.trans this

private theorem w890475 (hA : w718939 A c (map (algebraMap O K) W.polynomial)) (k : Fin 3)
    (p : MvPolynomial (Fin 3) O) (hp : w252018 (w961102 c) O k p = 0) :
    map (algebraMap O K) p ∈ Ideal.span {map (algebraMap O K) W.polynomial, X k - 1} := by
  let J : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {map (algebraMap O K) W.polynomial, X k - 1}
  let π : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ q, eval₂ (π.comp C) (fun i => π (X i)) q = π q := fun q =>
    (eval₂_comp_left π C X q).symm.trans (congrArg π (eval₂_eta q))
  have h1 : π (X k) = 1 :=
    (Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) |>.trans (map_one π)
  have u : IsUnit ((fun i => π (X i)) k) := by
    show IsUnit (π (X k))
    rw [h1]
    exact isUnit_one
  have hf : eval₂ (π.comp C) (fun i => π (X i)) (map (algebraMap O K) W.polynomial) = 0 :=
    (hπ _).trans ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨P, hP⟩ := (hA (MvPolynomial (Fin 3) K ⧸ J) (π.comp C) (fun i => π (X i)) ⟨k, u⟩).2 hf
  obtain ⟨hk, hy⟩ := w123946.v209447.w588642.w667821 c hP k
  have hk' := hk.2 u
  have r := w123946.w840403.rep (c.w255389 k) hk'
  have hc : (w123946.w840403.w882657 hk').comp (w772165 (w961102 c) k) = π.comp C :=
    w166646 (w961102 c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  have w445233 : (fun i => w123946.w840403.w882657 hk' ((w961102 c).ratio k i)) = fun i => π (X i) := funext fun i => by
    have h4 : π (X i) = π (X k) * ev P.v207258 (c.U k) (c.t k i) := hy u i
    exact (w123946.w840403.w362701 hk' _).symm.trans (h4.trans (by rw [h1]; exact one_mul _)).symm
  have h2 : eval₂ ((π.comp C).comp (algebraMap O K)) (fun i => π (X i)) p = 0 :=
    (congrArg₂ (fun φ g => eval₂ (φ.comp (algebraMap O K)) g p) hc w445233).symm.trans
      ((w838042 (w961102 c) O (w123946.w840403.w882657 hk') p).symm.trans ((congrArg (w123946.w840403.w882657 hk') hp).trans (map_zero _)))
  have h3 := (MvPolynomial.eval₂_map (algebraMap O K) (fun i => π (X i)) (π.comp C) p).trans h2
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 ((hπ _).symm.trans h3)

omit [Algebra O K] in
private theorem w030894 {F : Type} [Field F] [Algebra O F] [IsFractionRing O F] (k : Fin 3)
    (f p : MvPolynomial (Fin 3) O) (h : map (algebraMap O F) p ∈ Ideal.span {map (algebraMap O F) f, X k - 1}) :
    ∃ o ∈ nonZeroDivisors O, C o * p ∈ Ideal.span {f, X k - 1} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := O) (S := F)
  obtain ⟨⟨a', _, w802905, w122121, rfl⟩, ha⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) a
  obtain ⟨⟨b', _, w538570, w687105, rfl⟩, hb⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) b
  have w986238 : map (algebraMap O F) a' = a * C (algebraMap O F w802905) := by rw [← map_C]; exact ha.symm
  have w779527 : map (algebraMap O F) b' = b * C (algebraMap O F w538570) := by rw [← map_C]; exact hb.symm
  refine ⟨w802905 * w538570, mul_mem w122121 w687105, ?_⟩
  have e : C (w802905 * w538570) * p = C w538570 * a' * f + C w802905 * b' * (X k - 1) := by
    apply map_injective (algebraMap O F) (IsFractionRing.injective O F)
    simp only [map_mul, map_add, map_sub, map_C, map_X, map_one, w986238, w779527, ← hab]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem w372854 (hS : w146436) (hΔ : IsUnit W.Δ)
    (M : w595962.w405970 (Ideal.span {W.polynomial})) (k : Fin 3) :
    letI := ((M.w754557 k).comp C).toAlgebra; Algebra.Smooth O (M.ring k) := by
  letI := ((M.w754557 k).comp C).toAlgebra
  let φ : MvPolynomial (Fin 3) O →ₐ[O] M.ring k := ⟨M.w754557 k, fun _ => rfl⟩
  have surj : Function.Surjective φ := fun s =>
    let ⟨_, p, _, e⟩ := M.w069986 k s
    ⟨p, e⟩
  have ker : RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_le (I := RingHom.ker φ)).2 ?_)
    · let J : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {W.polynomial, X k - 1}
      let π : MvPolynomial (Fin 3) O →+* MvPolynomial (Fin 3) O ⧸ J := Ideal.Quotient.mk J
      obtain ⟨β, hβ⟩ := M.lift k (MvPolynomial (Fin 3) O ⧸ J) π
        (((Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).trans (map_one π))
        fun q hq => (Ideal.Quotient.eq_zero_iff_mem (I := J)).2
          (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hq)
      have : π p = 0 := (RingHom.congr_fun hβ p).symm.trans ((congrArg β (RingHom.mem_ker.1 hp)).trans (map_zero β))
      exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 this
    · rintro q (rfl | rfl)
      · exact M.w018069 k _ (Ideal.subset_span rfl)
      · show M.w754557 k (X k - 1) = 0
        rw [map_sub, M.w659158, map_one, sub_self]
  exact hS O (M.ring k) W k φ hΔ surj ker

private theorem w728849 (hS : w146436) (hΔ : IsUnit W.Δ) (M : w595962.w405970 (Ideal.span {W.polynomial}))
    (k : Fin 3) : Smooth (M.w667821 k ≫ M.space.hom) := by
  rw [M.w474781, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact w372854 hS hΔ M k

end Cubic

attribute [local instance] w595962.w405970.commRing

theorem w144128 : w425612 := by
  intro K _ W A c hΔ hA
  obtain ⟨M⟩ := w595962.w405970.v221347 _ (w234704 (w101491 W))
  have w573381 : ∀ k, ∀ p ∈ Ideal.span {W.polynomial}, w252018 (w961102 c) (𝓞 K) k p = 0 := fun k _ hp =>
    (Ideal.span_le (I := RingHom.ker (w252018 (w961102 c) (𝓞 K) k))).2
      (Set.singleton_subset_iff.2 (w079902 hA k)) hp
  choose α hα using fun k => M.lift k _ (w252018 (w961102 c) (𝓞 K) k) ((eval₂Hom_X' _ _ _).trans (c.one k)) (w573381 k)
  obtain ⟨j, hj⟩ := w391214 M hα
  have w441061 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors (𝓞 K), M.w754557 k (C o) * s = 0 := by
    intro k s hs
    obtain ⟨_, p, -, rfl⟩ := M.w069986 k s
    obtain ⟨o, ho, hm⟩ := w030894 k W.polynomial p
      (w890475 hA k p ((w902172 M hα k p).symm.trans hs))
    refine ⟨o, ho, ?_⟩
    rw [← map_mul]
    refine (Ideal.span_le (I := RingHom.ker (M.w754557 k))).2 ?_ hm
    rintro q (rfl | rfl)
    · exact M.w018069 k _ (Ideal.subset_span rfl)
    · show M.w754557 k (X k - 1) = 0
      rw [map_sub, M.w659158, map_one, sub_self]
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (Fin 3) _ M.w667821 M.cover
  have smooth : Smooth M.space.hom := IsZariskiLocalAtSource.of_openCover 𝒰 (w728849 Dual.w661528 hΔ M)
  have hinj : ∀ k, Function.Injective (α k) := by
    intro k
    letI := ((M.w754557 k).comp C).toAlgebra
    haveI := w372854 Dual.w661528 hΔ M k
    refine (injective_iff_map_eq_zero (α k)).2 fun s hs => ?_
    obtain ⟨o, ho, w936555⟩ := w441061 k s hs
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors ho
      (show o • s = o • (0 : M.ring k) by rw [smul_zero, Algebra.smul_def]; exact w936555)
  have w418967 : IsReduced M.space.left := by
    haveI : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    haveI : ∀ k, _root_.IsReduced (M.ring k) := fun k => isReduced_of_injective (α k) (hinj k)
    haveI : ∀ k : Fin 3, IsReduced (𝒰.X k) := fun k =>
      (affine_isReduced_iff _).2 (show _root_.IsReduced (M.ring k) from inferInstance)
    exact (IsReduced.iff_of_openCover (X := M.space.left) 𝒰).2 this
  refine ⟨M, j, smooth, w418967, w520952 M hα hj w441061, ?_⟩
  rintro R _ e P y ⟨k, hk, hu, hy⟩
  have r : w807688.w756521 (w123946.w840403.w882657 hk) ≫ ((w961102 c).affine k).fromSpec = P.v207258 :=
    w123946.w840403.rep ((w961102 c).affine k) hk
  have hc : (w123946.w840403.w882657 hk).comp (w772165 (w961102 c) k) = e :=
    w166646 (w961102 c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  refine ⟨k, hu.unit, (w123946.w840403.w882657 hk).comp (α k), ?_, fun o => ?_, fun i => ?_⟩
  · calc P.v207258 ≫ j = (w807688.w756521 (w123946.w840403.w882657 hk) ≫ ((w961102 c).affine k).fromSpec) ≫ j := by rw [r]
      _ = w807688.w756521 (w123946.w840403.w882657 hk) ≫ (((w961102 c).affine k).fromSpec ≫ j) := Category.assoc     _ _ _
      _ = w807688.w756521 (w123946.w840403.w882657 hk) ≫ (w807688.w756521 (α k) ≫ M.w667821 k) :=
        congrArg (fun g => w807688.w756521 (w123946.w840403.w882657 hk) ≫ g) (hj k)
      _ = w807688.w756521 ((w123946.w840403.w882657 hk).comp (α k)) ≫ M.w667821 k := by
        exact ((congrArg (· ≫ M.w667821 k) (w463656 (w123946.w840403.w882657 hk) (α k))).trans (Category.assoc       _ _ _)).symm
  · exact (congrArg (w123946.w840403.w882657 hk) (w100445 M hα k o)).trans (RingHom.congr_fun hc _)
  · rw [hy i, IsUnit.unit_spec, w123946.w840403.w362701 hk]
    exact congrArg (y k * w123946.w840403.w882657 hk ·) (w121803 M hα k i).symm

end w439130.w611278.w561494.w425612

namespace w439130.w611278.w561494

theorem w952861 : w425612 := w425612.w144128

end w439130.w611278.w561494
