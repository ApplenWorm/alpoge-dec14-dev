import P.M72959
import P.M39144

namespace v790910.w505485

open w217432 Filter Topology CategoryTheory AlgebraicGeometry w412742 w041941 MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : w870640} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {A : w589644 F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure w750543 (u : E → w300491 A σ) : Prop where
  zero : u 0 = 0
  w499379 : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).v207258 ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).v207258 ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z => ev (u z).v207258 V s) 0

theorem w042382 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ w300491 A σ}
    (h : w236420 t u) : w750543 u :=
  ⟨u.map_zero, fun W s hs => have := (h.w499379 W s).1.mem_nhds hs
    ⟨this, (h.w499379 W s).2.differentiableAt this⟩⟩

theorem w750543.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E → w300491 A σ}
    (h : w750543 u) (L : E' →L[ℂ] E) : w750543 fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.w499379 W s hs).1,
      DifferentiableAt.comp (g := fun z => ev (u z).v207258 W s) 0 (L.map_zero ▸ (h.w499379 W s hs).2)
        L.differentiableAt⟩⟩

namespace w862183

variable (C : w862183 A n)

noncomputable def t (l : Fin n) : C.S := algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def s (l : Fin n) : Γ(A.X.left, C.U) := (C.sec (C.t l)).choose

theorem w395293 {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    ev (v657442 w ≫ w384715 C.θ) C.U (C.s l) = w (C.t l) :=
  ((w888505 C.le w).2 _).trans (congrArg w (C.sec (C.t l)).choose_spec)

theorem v433296 {R : Type} [CommRing R] [Algebra F R] :
    (1 : w232236 F R ⟶ A.X) = v159054 ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [w315498, Category.assoc, ← C.one, MonObj.comp_one]

theorem w246067 (σ : F →+* ℂ) : (0 : w300491 A σ).v207258 = v657442 (σ.comp C.o.toRingHom) ≫ w384715 C.θ :=
  letI := σ.toAlgebra
  congrArg w384715 C.v433296

theorem v490969 : ⊤ ≤ (0 : w300491 A σ).v207258 ⁻¹ᵁ V ↔ ⊤ ≤ (v657442 C.o.toRingHom ≫ w384715 C.θ) ⁻¹ᵁ V := by
  rw [C.w246067]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := w355225 _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [w795110, Category.assoc] using (w888505 h σ).1

theorem w500023 {u : E → w300491 A σ} (h : w750543 u) : ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0, (u x).v207258 = v657442 (Z x) ≫ w384715 C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).v207258 ⁻¹ᵁ C.U → (u x).v207258 = v657442 w ≫ w384715 C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).v207258 ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ := v153612 (w384715 C.θ) (u x).v207258 (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := w925507 C.θ (P := (u x).hom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).v207258 ⁻¹ᵁ C.U := h.zero ▸ C.w246067 σ ▸ (w888505 C.le _).1
  have h3 := (h.w499379 _ 0 h0).1.mono h2
  refine ⟨Z, w833678 (w384715 C.θ) ((h2 0 h0).symm.trans (h.zero ▸ C.w246067 σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.w499379 _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (w888505 C.le _).2])

theorem v511422 {I : Type} [Fintype I] (h0 : ⊤ ≤ (v657442 C.o.toRingHom ≫ w384715 C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → w300491 A σ), w750543 u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => ev (u z).v207258 C.U (C.s l)) L 0 ∧
        HasFDerivAt (fun z i => ev (u z).v207258 V (t i)) M 0 ∧ ∀ v, M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => v851782 (fun a => w764152 (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, w617143, w020316, w209388⟩ := C.w500023 h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((w020316 (C.t l)).hasFDerivAt).congr_of_eventuallyEq
    (w209388.mono fun x hx => by simp only [hx, w395293]), hasFDerivAt_pi.2 fun i =>
    ((w528248 _ w020316 (by simpa only [z0, w795110, Category.assoc] using (w888505 h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (w209388.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 w617143 w020316, mulVec, dotProduct, w862183.t]

theorem w739279 (σ : F →+* ℂ) : ∃ u : (Fin n → ℂ) →+ w300491 A σ, w236420 C.s u ∧ DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ w300491 A σ)
      (L : E →L[ℂ] Fin n → ℂ), w750543 w → HasFDerivAt (fun z l => ev (w z).v207258 C.U (C.s l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, w430807⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = v159054 o ≫ C.θ := w430807 ▸ C.v433296
  obtain ⟨e₀, a1, a2, a3⟩ := w753420 (n := n) o
  have w277002 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have w747348 : e₀.symm 0 = o := by rw [← w277002, e₀.left_inv a1]
  obtain ⟨e, e1, e2, w694113⟩ : ∃ e : OpenPartialHomeomorph (w232236 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (v159054 w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = v159054 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (w591056 C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (w591056 C.θ), fun _ => rfl⟩
  have w464246 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : w232236 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      v159054 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (v159054 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z w512847 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := v807956 C.θ h (congrArg w384715 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((w512847 (g (C.t l))).div ((w512847 f).pow (k (C.t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.t l)))).congr ?_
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
  have := v600148 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := w041941.v044035 A
  obtain ⟨u, u1, w780697, w991243, ⟨k, w456038, w475049, w303567⟩, u4⟩ := w041149 hc hd
  have w614456 : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [w475049]; exact (a3 a).differentiableAt)
      w303567.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ w384715 (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ w384715 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (w384715 (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := w134673 (u z).toMul
    have w501216 : ∀ᶠ x in 𝓝 0, w384715 (u (z + x)).toMul = v657442 (productMap w (e₀.symm (k x))).toRingHom ≫
        w384715 ((v159054 includeLeft ≫ κ) * (v159054 includeRight ≫ C.θ)) := w456038.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, w694113, w029203]; rfl
    obtain ⟨w087246, w105579⟩ := w528248 (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (w614456 b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← w501216.self_of_nhds, add_zero]; exact hz) s
    have w317680 : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(w317680.eventually (w501216.and w087246)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ w105579)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((w317680.eventually w501216).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, w780697, w991243,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : w300491 A σ => ⊤ ≤ P.v207258 ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.w246067 σ ▸ (w888505 C.le _).1)
  · refine (w303567.add_const fun l => o (C.t l)).congr_of_eventuallyEq ?_
    filter_upwards [w456038, (w475049 ▸ w303567.continuousAt.tendsto :).eventually
      (w277002 ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [w694113] at h1
    refine (congrArg (fun P => ev (w384715 P) C.U (C.s l)) h1).trans ((C.w395293 _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, w617143, w020316, w209388⟩ := C.w500023 hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, w617143 x⟩
    have w574720 : ∀ᶠ x in 𝓝 0, (w x).hom = v159054 (Z' x) ≫ C.θ :=
      w209388.mono fun x hx => Over.OverMorphism.ext hx
    have w251368 : Z' 0 = o := w430807 ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (w574720.mono fun x hx => hx.symm) ?_
      rw [ho, ← w251368]
      exact ((w816819 C.θ).tendsto _).comp (w373976.2 fun a => (w020316 a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.t l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [w209388, w574720] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, w395293]
      rfl

end w862183

theorem w841299 {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem v044035 {t : Fin (dim A) → Γ(A.X.left, V)} {u : (Fin (dim A) → ℂ) →+ w300491 A σ}
    (h : w236420 t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (dim A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (dim A) → ℂ) →+ w300491 A τ, w236420 t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ w300491 A σ)
      (M : E →L[ℂ] Fin (dim A) → ℂ), w750543 w → HasFDerivAt (fun z i => ev (w z).v207258 V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := w219878 A
  have h0 := C.v490969.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.v511422 h0 t
  obtain ⟨L, M, l1, w079641, w166225⟩ := hc σ _ u (w042382 h)
  obtain rfl := h.deriv.unique w079641
  obtain ⟨c1, c2⟩ := w841299 w166225
  obtain ⟨u₀, -, w475049, w303567, w824431⟩ := C.w739279 σ
  have e := w824431 _ u L (w042382 h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((w166225 _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (w166225 _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (w303567.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (w166225 v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.w739279 τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, w066881, w894543⟩ := hc τ _ _ ((w042382 v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l => ev (v z).v207258 C.U (C.s l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.w499379 W s).1.preimage N.continuous,
        (v1.w499379 W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.v490969.2 h0, w066881.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)⟩
    rw [w894543, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, w066881, w894543⟩ := hc σ _ w hw
    rw [w824431 E w L' hw m1, e, hM.unique w066881, c2, w894543, (inv σ _).1]

end v790910.w505485
