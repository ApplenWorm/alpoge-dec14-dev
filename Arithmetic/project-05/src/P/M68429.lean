import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import P.M05327
import P.M97264

namespace w403962.w864268.Complex

open CategoryTheory AlgebraicGeometry MonObj Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem w532915 (A : w667230 F) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : w189154 F S ⟶ A.X)
    (_ : IsOpenImmersion (w860752 θ)) (o : S →ₐ[F] ℂ), 1 = w619155 o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := w871846 (1 : w189154 F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : w860752 θ ≫ A.X.hom = Affine.w155758 (algebraMap F R) := Over.w θ
  have h1 : Smooth (Affine.w155758 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, w619155 (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (Affine.w155758 (algebraMap R (Localization.Away f)) ≫
      w860752 θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← w013473]
  congr 2
  ext a
  simp

theorem w261818 (A : w667230 F) :
    ∃ (g : ℕ) (e : OpenPartialHomeomorph (w189154 F ℂ ⟶ A.X) (Fin g → ℂ)),
    w199379 e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : w189154 F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (w189154 F ℂ ⟶ A.X) → (w189154 F ℂ ⟶ A.X),
      (∀ P, Affine.w155758 (starRingEnd ℂ) ≫ w860752 P = w860752 (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := w532915 A
  obtain ⟨t, e₀, a1, a2, a3, w560602⟩ := w492131 (n := n) o
  have w277002 : e₀ o = 0 := funext fun l => by simp [a2]
  have w747348 : e₀.symm 0 = o := by rw [← w277002, e₀.left_inv a1]
  obtain ⟨e, e1, e2, w694113⟩ : ∃ e : OpenPartialHomeomorph (w189154 F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (w619155 w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = w619155 (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (w565807 θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (w565807 θ), fun _ => rfl⟩
  have w464246 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : w189154 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      w619155 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (w619155 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z w512847 h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      w370375 θ h (congrArg w860752 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((w512847 (g (t l))).div ((w512847 f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
    filter_upwards [(w512847 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : w199379 e := ⟨e1, by rw [ho, e2, w277002], by
    simp only [w694113, w668480]
    refine w464246 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← w668480, Prod.fst_zero, Prod.snd_zero, w747348, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : w189154 F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨Affine.w155758 o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (w860752 θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ :=
        nonempty_preirreducible_inter h2 (w860752 θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ :=
        Affine.w475244 (h2.preimage (w860752 θ).continuous) h3
      refine h4 (w560602 hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(w431833 θ).continuousAt.preimage_mem_nhds
        (ho ▸ w180554 hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra w911673
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit w911673))
        ⟨w860752 Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => w860752 P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := w308584 φ.left (w860752 P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [w694113, Category.assoc]
    exact (w464246 _ _ a3 (by rw [w747348, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : w189154 F ℂ ⟶ A.X,
      w860752 P ≫ A.X.hom = Affine.w155758 (algebraMap F ℂ) := fun P => Over.w P
    have h1 : Affine.w155758 ((starRingEnd ℂ).comp (algebraMap F ℂ)) = Affine.w155758
      (algebraMap F ℂ) := by
      rw [Affine.w777247, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (Affine.w529677 h1)⟩
    have h2 : ∀ P, c P = w619155 s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (w565807 θ).injective (by
      simp only [w013473, Category.assoc, ← ho, comp_one])
    constructor
    · refine w080831 fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← w013473]
      exact (w431833 h).comp (w145049.continuous_iff.2
        (continuous_pi fun a => (w470966 a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [w277002 ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [w694113, h2, ← Category.assoc, ← w013473, e2, Pi.star_apply, a2, id, ← congrFun hx l,
        a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end w403962.w864268.Complex

namespace w403962.w864268

open Filter Topology
section
open Polynomial w403962.w864268.Complex
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}
  [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

theorem w717483 [Algebra.IsStandardEtale
    (MvPolynomial (Fin n) F) S] (o : S →ₐ[F] ℂ) :
    ∃ e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ), o ∈ e.source ∧
      (∀ w l, e w l = w (algebraMap (MvPolynomial (Fin n) F) S (.X l)) -
        o (algebraMap (MvPolynomial (Fin n) F) S (.X l))) ∧
      ∀ a, AnalyticAt ℂ (fun x => e.symm x a) 0 := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  let t : Fin n → S := fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)
  let c : (S →ₐ[F] ℂ) → (Fin n → ℂ) × ℂ := fun w => (fun l => w (t l), w P.x)
  have cc : Continuous c :=
    (continuous_pi fun l => Complex.w470966 _).prodMk
    (Complex.w470966 _)
  have h0 : ∀ w : S →ₐ[F] ℂ, w.comp (IsScalarTower.toAlgHom F _ S) = MvPolynomial.aeval (c w).1 :=
    fun w => MvPolynomial.algHom_ext fun l => by simp [c, t]
  have h1 : ∀ (w : S →ₐ[F] ℂ) (q : (MvPolynomial (Fin n) F)[X]),
      w (aeval P.x q) = Complex.w588340 q (c w) := fun w q => by
    rw [Complex.w588340, ← h0]
    exact hom_eval₂ q _ (w : S →+* ℂ) P.x
  have hf : ∀ w, Complex.w588340 P.f (c w) = 0 := fun w => by rw [← h1, P.hasMap.1, map_zero]
  have hg : ∀ w, Complex.w588340 P.g (c w) ≠ 0 := fun w => h1 w _ ▸ (P.hasMap.2.map w).ne_zero
  choose p k hp using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have h2 : ∀ (w : S →ₐ[F] ℂ) a, w a = Complex.w588340 (p a) (c w) / Complex.w588340 P.g
    (c w) ^ k a := fun w a => by
    rw [eq_div_iff (pow_ne_zero _ (hg w)), ← h1, ← h1, ← hp, map_mul, map_pow]
  have h3 : ∀ z, Complex.w588340 P.f z = 0 → Complex.w588340 P.g z ≠ 0 → ∃ w, c w = z :=
    fun z a b => by
    let _ := (MvPolynomial.aeval z.1 : _ →ₐ[F] ℂ).toAlgebra
    have : IsScalarTower F (MvPolynomial (Fin n) F) ℂ :=
      .of_algebraMap_eq fun a => ((MvPolynomial.aeval z.1).commutes a).symm
    let u := (P.lift z.2 ⟨a, b.isUnit⟩).comp P.equivRing.toAlgHom
    exact ⟨u.restrictScalars F, Prod.ext (funext fun l => (u.commutes _).trans
      (MvPolynomial.aeval_X _ _)) 
        ((congrArg (P.lift z.2 ⟨a, b.isUnit⟩) P.equivRing_x).trans (P.lift_X _ _))⟩
  have := Nonempty.intro o
  choose! m hm using h3
  obtain ⟨φ₀, f1, f2, w207706⟩ := Complex.w470498 P.f (z := c o)
    (h1 o _ ▸ (P.hasMap.isUnit_derivative_f.map o).ne_zero)
  obtain ⟨φ, f1, f2, w207706, w816711⟩ : ∃ φ : OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ),
      c o ∈ φ.source ∧ (∀ y, φ y = (y.1, Complex.w588340 P.f y)) ∧ AnalyticAt ℂ φ.symm (φ (c o)) ∧
      ∀ y ∈ φ.source, Complex.w588340 P.g y ≠ 0 :=
    ⟨φ₀.restrOpen _ (isOpen_ne_fun (Complex.w612528 P.g) continuous_const), ⟨f1, hg o⟩,
      f2, w207706,
      fun _ h => h.2⟩
  let j : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun x => (x + (c o).1, 0)
  have w934057 : ∀ x, AnalyticAt ℂ j x :=
    fun x => (analyticAt_id.add analyticAt_const).prod analyticAt_const
  have w391106 : Continuous j := by fun_prop
  have h4 : ∀ w, j ((c w).1 - (c o).1) = φ (c w) := fun w => by simp [j, f2, hf]
  have h5 : ∀ x, j x ∈ φ.target → c (m (φ.symm (j x))) = φ.symm (j x) := fun x hx =>
    hm _ (congrArg Prod.snd ((f2 _).symm.trans (φ.right_inv hx))) (w816711 _ (φ.map_target hx))
  let e : OpenPartialHomeomorph (S →ₐ[F] ℂ) (Fin n → ℂ) :=
    { toFun w := (c w).1 - (c o).1
      invFun x := m (φ.symm (j x))
      source := c ⁻¹' φ.source
      target := j ⁻¹' φ.target
      map_source' w hw := by rw [Set.mem_preimage, h4]; exact φ.map_source hw
      map_target' x hx := by rw [Set.mem_preimage, h5 x hx]; exact φ.map_target hx
      left_inv' w hw := AlgHom.ext fun a => by rw [h4, φ.left_inv hw, h2, hm _ (hf w) (hg w), ← h2]
      right_inv' x hx := by
        rw [h5 x hx, sub_eq_iff_eq_add]
        exact congrArg Prod.fst ((f2 _).symm.trans (φ.right_inv hx))
      open_source := φ.open_source.preimage cc
      open_target := φ.open_target.preimage w391106
      continuousOn_toFun := (cc.fst.sub continuous_const).continuousOn
      continuousOn_invFun :=
        Complex.w145049.continuousOn_iff.2 (continuousOn_pi.2 fun a => by
        have w911673 := φ.continuousOn_symm.comp w391106.continuousOn (Set.mapsTo_preimage _ _)
        exact (((Complex.w612528 (p a)).comp_continuousOn w911673).div
          (((Complex.w612528 P.g).comp_continuousOn w911673).pow (k a))
          fun x hx => pow_ne_zero _ (w816711 _ (φ.map_target hx))).congr fun x hx =>
            (h2 _ a).trans (by rw [h5 x hx]; rfl)) }
  have e0 : e o = 0 := sub_self _
  have e1 : ∀ᶠ x in 𝓝 0, x ∈ e.target := e.open_target.mem_nhds (e0 ▸ e.map_source f1)
  refine ⟨e, f1, fun _ _ => rfl, fun a => ?_⟩
  · have w911673 := w207706.comp_of_eq (w934057 0) (by rw [← h4, sub_self])
    exact (((Complex.w408791 (p a) _).comp w911673).div
      (((Complex.w408791 P.g _).comp w911673).pow (k a))
      (pow_ne_zero _ (w816711 _ (φ.map_target e1.self_of_nhds)))).congr (e1.mono fun x hx =>
        ((h2 _ a).trans (by rw [show c (e.symm x) = _ from h5 x hx]; rfl)).symm)

end

section
open Metric

theorem w979091 {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : V →+ W} {L : V →L[ℝ] W} (h : HasFDerivAt F L 0) (v : V) :
    F v = L v := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (h.lim v (c := fun n : ℕ => (n : ℝ)) (l := atTop)
      (tendsto_natCast_atTop_atTop.congr fun n => by simp))
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [zero_add, map_zero, sub_zero, Nat.cast_smul_eq_nsmul, ← map_nsmul,
    w061427.w329117 hn]

theorem w329098 {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [CompactSpace G] {g : ℕ} {e : OpenPartialHomeomorph G (Fin g → ℂ)}
    (he : w199379 e) (hd : ∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : G => x ^ N) :
    ∃ ex : (Fin g → ℂ) →+ Additive G, Function.Surjective ex ∧ DiscreteTopology ex.ker ∧
      Submodule.span ℝ (ex.ker : Set (Fin g → ℂ)) = ⊤ ∧
      (∃ k : (Fin g → ℂ) → Fin g → ℂ, (∀ᶠ v in 𝓝 0, (ex v).toMul = e.symm (k v)) ∧ k 0 = 0 ∧
        HasFDerivAt k (ContinuousLinearMap.id ℂ _) 0) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E →+ Additive G)
        (L : E →L[ℝ] (Fin g → ℂ)), Tendsto (fun v => (w v).toMul) (𝓝 0) (𝓝 1) →
        HasFDerivAt (fun v => e (w v).toMul) L 0 → ∀ v, w v = ex (L v) := by
  classical
  have u0 : e.symm 0 = 1 := he.zero ▸ e.left_inv he.mem
  have t0 : Tendsto e.symm (𝓝 0) (𝓝 1) := he.zero ▸ e.tendsto_symm he.mem
  have t1 : Tendsto e (𝓝 1) (𝓝 0) := he.zero ▸ (e.continuousAt he.mem).tendsto
  have l1 : ∀ᶠ a in 𝓝 1, e.symm (e a) = a := e.eventually_left_inverse he.mem
  have w079641 : ∀ᶠ x in 𝓝 0, e (e.symm x) = x := he.zero ▸ e.eventually_right_inverse' he.mem
  have p1 : Tendsto (Prod.fst : (Fin g → ℂ) × (Fin g → ℂ) → _) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto 0
  have p2 : Tendsto (Prod.snd : (Fin g → ℂ) × (Fin g → ℂ) → _) (𝓝 0) (𝓝 0) :=
    continuous_snd.tendsto 0
  have tm : ∀ {f f' : (Fin g → ℂ) × (Fin g → ℂ) → Fin g → ℂ}, Tendsto f (𝓝 0) (𝓝 0) →
      Tendsto f' (𝓝 0) (𝓝 0) → Tendsto (fun z => e.symm (f z) * e.symm (f' z)) (𝓝 0) (𝓝 1) :=
    fun h h' => by simpa using (t0.comp h).mul (t0.comp h')
  obtain ⟨l, a0, a1, a2⟩ := w061427.w684846 he.law (w079641.mono fun x h => by
    simp [u0, h])
    (w079641.mono fun x h => by simp [u0, h]) (by
      filter_upwards [(tm p1 p2).eventually l1, (tm p1 p1).eventually l1,
        (tm p2 p2).eventually l1] with z h1 h2 h3
      simp only [h1, h2, h3]
      rw [mul_mul_mul_comm])
  replace a1 : HasStrictFDerivAt l (ContinuousLinearEquiv.refl ℝ (Fin g → ℂ) :
    (Fin g → ℂ) →L[ℝ] Fin g → ℂ) 0 := a1
  obtain ⟨k, w456038, w475049, w303567⟩ : ∃ k : (Fin g → ℂ) → Fin g → ℂ, (∀ᶠ x in 𝓝 0, k (l x) = x) ∧
      (∀ᶠ x in 𝓝 0, l (k x) = x) ∧ HasFDerivAt k (ContinuousLinearMap.id ℝ _) 0 :=
    ⟨_, a1.eventually_left_inverse, by simpa only [a0] using a1.eventually_right_inverse,
      by simpa only [a0] using! a1.to_localInverse.hasFDerivAt⟩
  have w450000 : k 0 = 0 := by simpa only [a0] using w456038.self_of_nhds
  have t2 : Tendsto k (𝓝 0) (𝓝 0) := by simpa only [w450000] using w303567.continuousAt.tendsto
  have w823203 : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [a0] using a1.continuousAt.tendsto
  have pair : ∀ {f f' : (Fin g → ℂ) × (Fin g → ℂ) → Fin g → ℂ}, Tendsto f (𝓝 0) (𝓝 0) →
      Tendsto f' (𝓝 0) (𝓝 0) → Tendsto (fun z => (f z, f' z)) (𝓝 0) (𝓝 0) :=
    fun h h' => h.prodMk_nhds h'
  obtain ⟨F, hF⟩ :=
    w061427.w461435 (E := fun v => Additive.ofMul (e.symm (k v))) (by
    have h1 := tm (t2.comp p1) (t2.comp p2)
    filter_upwards [(pair (t2.comp p1) (t2.comp p2)).eventually a2, p1.eventually w475049,
      p2.eventually w475049, h1.eventually l1, (t1.comp h1).eventually w456038] with z h2 h3 h4 h5 w911673
    simp only [Function.comp] at h2 h5 w911673
    rw [h3, h4] at h2
    rw [← h2, w911673, h5]
    rfl)
  have w748634 : Tendsto (fun v => (F v).toMul) (𝓝 0) (𝓝 1) :=
    (t0.comp t2).congr' (hF.mono fun v h => by simp [h])
  have w747348 : ∀ᶠ a in 𝓝 1, F (l (e a)) = Additive.ofMul a := by
    filter_upwards [(w823203.comp t1).eventually hF, t1.eventually w456038, l1] with a h1 h2 h3
    simpa only [Function.comp, h2, h3] using h1
  have hs : Function.Surjective F := fun a => by
    let H : Subgroup G := F.range.toSubgroup'
    have h1 : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (w747348.mono fun a h => ⟨_, h⟩)
    have := H.quotient_finite_of_isOpen h1
    obtain ⟨b, hb⟩ := hd H.index H.index_ne_zero_of_finite a.toMul
    have h2 : a.toMul ∈ H := hb ▸ H.pow_index_mem b
    exact h2
  refine ⟨F, hs, ?_, ?_, ⟨k, hF.mono fun v h => congrArg Additive.toMul h, w450000,
    hasFDerivAt_of_restrictScalars ℝ w303567 rfl⟩, fun E _ _ w L w874698 h2 => ?_⟩
  · have h1 : ∀ᶠ v in 𝓝 0, F v = 0 → v = 0 := by
      filter_upwards [hF, t2.eventually w079641, w475049] with v h1 h2 h3 h4
      have h5 : e.symm (k v) = 1 := h1.symm.trans h4
      rw [← h3, ← h2, h5, he.zero, a0]
    obtain ⟨U, h2, h3, h4⟩ := _root_.eventually_nhds_iff.1 h1
    refine discreteTopology_iff_isOpen_singleton_zero.2 ⟨U, h3, Set.ext fun v => ⟨fun h => ?_, ?_⟩⟩
    · exact Subtype.ext (h2 _ h v.2)
    · rintro rfl
      exact h4
  · have h1 : ∀ᶠ a in 𝓝 (1 : G), ∃ v, ‖v‖ ≤ 1 ∧ F v = Additive.ofMul a := by
      filter_upwards [w747348, (w823203.comp t1).eventually (closedBall_mem_nhds 0 one_pos)] with a h h'
      exact ⟨_, mem_closedBall_zero_iff.1 h', h⟩
    obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover
      (fun a : G => {b | ∃ v, ‖v‖ ≤ 1 ∧ F v = Additive.ofMul (a⁻¹ * b)}) fun a =>
        ((continuous_const_mul a⁻¹).tendsto' a 1 (inv_mul_cancel a)).eventually h1
    choose s hs using hs
    refine w061427.w900047 (R := 1 + ∑ a ∈ T,
      ‖s (Additive.ofMul a)‖) fun v => ?_
    obtain ⟨a, h2, w, h3, h4⟩ := Set.mem_iUnion₂.1 (hT.ge (Set.mem_univ (F v).toMul))
    refine ⟨v - (w + s (Additive.ofMul a)), ?_, ?_⟩
    · simp [h4, hs]
    · rw [sub_sub_cancel]
      exact (norm_add_le _ _).trans (add_le_add h3
        (Finset.single_le_sum (f := fun a => ‖s (Additive.ofMul a)‖) (fun _ _ => norm_nonneg _) h2))
  · have w087246 : Tendsto (Prod.fst : E × E → _) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    have w105579 : Tendsto (Prod.snd : E × E → _) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
    obtain ⟨F', hF'⟩ :=
      w061427.w461435 (E := fun v => l (e (w v).toMul)) (by
      filter_upwards [((t1.comp (w874698.comp w087246)).prodMk_nhds (t1.comp (w874698.comp w105579))).eventually a2,
        (w874698.comp w087246).eventually l1, (w874698.comp w105579).eventually l1] with z h3 h4 h5
      simp only [Function.comp] at h3 h4 h5
      rw [← h3, h4, h5, map_add, toMul_add])
    have h3 : HasFDerivAt F' L 0 := by
      have w911673 : (fun v => e (w v).toMul) 0 = 0 := by simp [he.zero]
      have h4 := HasFDerivAt.comp (0 : E) (w911673.symm ▸ a1.hasFDerivAt) h2
      exact (h4.congr_of_eventuallyEq hF').congr_fderiv (by ext; simp)
    refine w061427.w799860 (F := w) (F' :=
      F.comp L.toLinearMap.toAddMonoidHom) ?_
    filter_upwards [hF', w874698.eventually w747348] with v h4 h5
    rw [w979091 h3] at h4
    exact h5.symm.trans (congrArg F h4.symm)

end

section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

structure w040248 (ρ : S →+* ℂ) (i : F →+* S) {M : Type} [AddCommGroup M] [Module ℂ M]
    (D : S →+ M) :
    Prop where
  mul : ∀ a b, D (a * b) = ρ a • D b + ρ b • D a
  const : ∀ r, D (i r) = 0

def w028781 (o : S →+* F) (i : F →+* S) (t : Fin n → S) (a x : S) (d : F) : Prop :=
  ∃ c : Fin n → F, ∀ (e : F →+* ℂ) (M : Type) [AddCommGroup M] [Module ℂ M] (D : S →+ M),
    w040248 (e.comp o) i D → D a = e d • D x + ∑ l, e (c l) • D (t l)

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

theorem w028781.add (h : w028781 o i t a x d)
    (h' : w028781 o i t b x d') :
    w028781 o i t (a + b) x (d + d') := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c', fun e M _ _ D hD => ?_⟩
  simp only [map_add, h e M D hD, h' e M D hD, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem w028781.mul (h : w028781 o i t a x d)
    (h' : w028781 o i t b x d') :
    w028781 o i t (a * b) x (o a * d' + o b * d) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨o a • c' + o b • c, fun e M _ _ D hD => ?_⟩
  rw [hD.mul, h e M D hD, h' e M D hD]
  simp only [map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, smul_add, Finset.smul_sum, RingHom.comp_apply]
  abel

theorem w028781.const (r : F) : w028781 o i t (i r) x 0 :=
  ⟨0, fun e M _ _ D hD => by simp [hD.const]⟩

theorem w028781.v058612 (h : w028781 o i t (a * b) x 0)
    (h' : w028781 o i t b x 0) (hb : o b ≠ 0) :
    w028781 o i t a x 0 := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨(o b)⁻¹ • (c - o a • c'), fun e M _ _ D hD => ?_⟩
  have := h e M D hD
  rw [hD.mul, h' e M D hD, map_zero, zero_smul, zero_add, zero_add, ← eq_sub_iff_add_eq',
    RingHom.comp_apply, ← eq_inv_smul_iff₀ ((map_ne_zero e).2 hb)] at this
  rw [this]
  simp only [map_zero, zero_smul, zero_add, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul,
    map_inv₀, map_sub, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    RingHom.comp_apply]

open Polynomial in
theorem w902896 [Algebra F S]
    [Algebra (MvPolynomial (Fin n) F) S]
    [IsScalarTower F (MvPolynomial (Fin n) F) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S] (o : S →+* F) (a y : S) :
    w028781 o (algebraMap F S) (fun l =>
      algebraMap (MvPolynomial (Fin n) F) S (.X l)) a y 0 := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
  have h1 : ∀ (x : S) (r : MvPolynomial (Fin n) F), w028781 o (algebraMap F S)
      (fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)) (algebraMap _ S r) x 0 :=
        fun x r => by
    induction r using MvPolynomial.induction_on with
    | C r =>
      exact IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n) F) S r ▸
        w028781.const r
    | add p q hp hq => simpa using hp.add hq
    | mul_X p l hp =>
      simpa using hp.mul (b := algebraMap (MvPolynomial (Fin n) F) S (.X l)) (d' := 0)
        ⟨Pi.single l 1, fun e M _ _ D _ => by simp [Pi.single_apply, apply_ite e, ite_smul]⟩
  have h2 : ∀ q : (MvPolynomial (Fin n) F)[X], w028781 o (algebraMap F S)
      (fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)) (aeval P.x q) P.x
      (o (aeval P.x (derivative q))) := fun q => by
    induction q using Polynomial.induction_on with
    | C r => simpa using h1 P.x r
    | add p q hp hq => simpa using hp.add hq
    | monomial k r h =>
      have := h.mul (b := P.x) (d' := 1) ⟨0, fun e M _ _ D _ => by simp⟩
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X]
      simpa only [map_mul, map_add, aeval_X, mul_one, add_comm, mul_comm (o P.x)] using this
  have h3 : ∀ q : (MvPolynomial (Fin n) F)[X], w028781 o (algebraMap F S)
      (fun l => algebraMap (MvPolynomial (Fin n) F) S (.X l)) (aeval P.x q) y 0 := fun q => by
    obtain ⟨c, hc⟩ := h2 P.f
    obtain ⟨c', hc'⟩ := h2 q
    have u := (P.hasMap.isUnit_derivative_f.map o).ne_zero
    refine ⟨c' - (o (aeval P.x (derivative q)) * (o (aeval P.x (derivative P.f)))⁻¹) • c,
      fun e M _ _ D hD => ?_⟩
    have := hc e M D hD
    rw [P.hasMap.1, map_zero, eq_comm, add_eq_zero_iff_eq_neg,
      ← eq_inv_smul_iff₀ ((map_ne_zero e).2 u)] at this
    rw [hc' e M D hD, this]
    simp only [map_zero, zero_smul, zero_add, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul,
      map_inv₀, map_sub, mul_smul, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_neg]
    abel
  obtain ⟨p, k, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
  rw [← map_pow] at hp
  exact w028781.v058612 (hp ▸ h3 p) (h3 _) (by
    rw [map_pow]; exact ((P.hasMap.2.pow k).map o).ne_zero)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem w066219 {Z : E → S →+* ℂ} {e : F →+* ℂ} (h1 : ∀ x q, Z x (i q) = e q)
    (h2 : ∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) : ∃ D : S →+ (E →L[ℂ] ℂ),
      w040248 (Z 0) i D ∧ ∀ a, D a = fderiv ℂ (fun x => Z x a) 0 :=
  ⟨AddMonoidHom.mk' (fun a => fderiv ℂ (fun x => Z x a) 0) fun a b => by
    simp only [map_add]; exact fderiv_fun_add (h2 a) (h2 b),
    ⟨fun a b => by simpa only [map_mul, AddMonoidHom.mk'_apply] using fderiv_fun_mul (h2 a) (h2 b),
      fun r => by simp [h1]⟩, fun _ => rfl⟩

end

theorem w474536 (K : Type) [Field K] :
    ∀ (s : ℕ) (m : Ideal (MvPolynomial (Fin s) K))
    [m.IsMaximal], m.height = s
  | 0, m, _ => by
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsMaximal.ne_top ‹m.IsMaximal›)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h
    exact nonpos_iff_eq_zero.mp (WithBot.coe_le_coe.mp (h.trans_eq (by simp)))
  | s + 1, m, _ => by
    let e := (MvPolynomial.finSuccEquiv K s).toRingEquiv
    have : (m.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : ((m.map e).under (MvPolynomial (Fin s) K)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing _
    have : (m.map e).LiesOver ((m.map e).under (MvPolynomial (Fin s) K)) := ⟨rfl⟩
    rw [← e.height_map m, Polynomial.height_eq_height_add_one ((m.map e).under _),
      w474536 K s]
    rfl

theorem w017535 {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] {n : ℕ} (h : Algebra.trdeg K R ≤ n) : ringKrullDim R ≤ n := by
  obtain ⟨s, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg K R
  have h1 := (trdeg_le_of_injective g hg).trans h
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  let _ := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) R := ⟨hi⟩
  refine (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g.toRingHom) fun p q hpq =>
    Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin s) K) hpq).trans ?_
  rw [← ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simpa using h1

end w403962.w864268
