import P.M64572
import P.M82644
import P.M32830

namespace w217432.w041941

open CategoryTheory AlgebraicGeometry MonObj w412742 Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem w001411 (A : w589644 F) : ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : w232236 F S ⟶ A.X)
    (_ : IsOpenImmersion (w384715 θ)) (o : S →ₐ[F] ℂ), 1 = v159054 o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := w134673 (1 : w232236 F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : w384715 θ ≫ A.X.hom = v657442 (algebraMap F R) := Over.w θ
  have h1 : Smooth (v657442 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, v159054 (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (v657442 (algebraMap R (Localization.Away f)) ≫ w384715 θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← w315498]
  congr 2
  ext a
  simp

theorem v044035 (A : w589644 F) : ∃ (g : ℕ) (e : OpenPartialHomeomorph (w232236 F ℂ ⟶ A.X) (Fin g → ℂ)),
    w449565 e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : w232236 F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (w232236 F ℂ ⟶ A.X) → (w232236 F ℂ ⟶ A.X), (∀ P, v657442 (starRingEnd ℂ) ≫ w384715 P = w384715 (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := w001411 A
  obtain ⟨t, e₀, a1, a2, a3, w560602⟩ := w205784 (n := n) o
  have w277002 : e₀ o = 0 := funext fun l => by simp [a2]
  have w747348 : e₀.symm 0 = o := by rw [← w277002, e₀.left_inv a1]
  obtain ⟨e, e1, e2, w694113⟩ : ∃ e : OpenPartialHomeomorph (w232236 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (v159054 w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = v159054 (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (w591056 θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (w591056 θ), fun _ => rfl⟩
  have w464246 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : w232236 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      v159054 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (v159054 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z w512847 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := v807956 θ h (congrArg w384715 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((w512847 (g (t l))).div ((w512847 f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
    filter_upwards [(w512847 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : w449565 e := ⟨e1, by rw [ho, e2, w277002], by
    simp only [w694113, w029203]
    refine w464246 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← w029203, Prod.fst_zero, Prod.snd_zero, w747348, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : w232236 F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨v657442 o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (w384715 θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ := nonempty_preirreducible_inter h2 (w384715 θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ := w945814 (h2.preimage (w384715 θ).continuous) h3
      refine h4 (w560602 hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(w816819 θ).continuousAt.preimage_mem_nhds (ho ▸ w303760 hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra w911673
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit w911673))
        ⟨w384715 Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => w384715 P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := w200501 φ.left (w384715 P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [w694113, Category.assoc]
    exact (w464246 _ _ a3 (by rw [w747348, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : w232236 F ℂ ⟶ A.X, w384715 P ≫ A.X.hom = v657442 (algebraMap F ℂ) := fun P => Over.w P
    have h1 : v657442 ((starRingEnd ℂ).comp (algebraMap F ℂ)) = v657442 (algebraMap F ℂ) := by
      rw [w795110, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (w287040 h1)⟩
    have h2 : ∀ P, c P = v159054 s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (w591056 θ).injective (by
      simp only [w315498, Category.assoc, ← ho, comp_one])
    constructor
    · refine w586748 fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← w315498]
      exact (w816819 h).comp (v602423.continuous_iff.2 (continuous_pi fun a => (w496541 a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [w277002 ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [w694113, h2, ← Category.assoc, ← w315498, e2, Pi.star_apply, a2, id, ← congrFun hx l, a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end w217432.w041941
