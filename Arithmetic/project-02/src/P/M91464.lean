import P.M47555
import P.M79049
import P.M81985
import P.M59502

section
open w403962.v227629 w403962.w732699
namespace w403962.w864268.w552837

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem w432014 {K : w982096} {A : w667230 K} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'')
      (P : w765524 A i) :
    w765524.w560990 A ψ' h' (w765524.w560990 A ψ h P) = w765524.w560990 A χ h'' P := by
  subst w
  apply w765524.ext
  show CategoryTheory.CategoryStruct.comp (w894328 ψ')
    (CategoryTheory.CategoryStruct.comp (w894328 ψ) P.v036027) = _
  rw [← CategoryTheory.Category.assoc, w261056]
  rfl

variable {K : w982096} {A : w667230 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits w403962.w864268.Complex TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem w421622 {F : w982096} {B : w667230 F}
    {φ : w316265 A →+ w316265 B} (h : w480440 φ) (a : w771560 A)
    (b : w771560 B) :
    ∃ J : Matrix (Fin (w997497 B)) (Fin (w997497 A)) w456366,
      ∀ (e : w456366 →+* ℂ) σ σ' (p : e.comp (algebraMap K w456366) = σ)
      (p' : e.comp (algebraMap F w456366) = σ') (u : _ →+ w765524 A σ)
        (v : _ →+ w765524 B σ'), w420814 a.t u → w420814 b.t v →
        ∀ z, w736953 h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := w845392 A
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : w456366 →+* ℂ := (IsAlgClosed.lift : w456366 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, w407711⟩ := a.exp (e₀.comp (algebraMap K w456366))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F w456366))
  obtain ⟨c, hc⟩ := C.w256866 (C.w645860.1 (u₀.map_zero ▸ w407711.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] w456366)) ⟶ w510644 A := pullback.lift
    (Affine.w155758 (includeLeft (R := K) (S := K) (B := w456366)).toRingHom ≫
      Complex.w860752 C.θ)
    (Affine.w155758 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show Complex.w860752 C.θ ≫ A.X.hom = Affine.w155758
        (algebraMap K C.S) from Over.w C.θ,
        ← Affine.w777247, ← Affine.w777247]
      exact congrArg Affine.w155758 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : w456366 →+* Ω)
    (P : w765524 A (e.comp (algebraMap K w456366)))
      (w : C.S ⊗[K] w456366 →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) →
        (∀ q, w (1 ⊗ₜ q) = e q) →
      P.v036027 = Affine.w155758 z ≫ Complex.w860752 C.θ →
        (w736953 h e rfl rfl P).v036027 = Affine.w155758 w ≫ j ≫ w552870 h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ w552870 h) (pullback.hom_ext ?_ ?_)
    · rw [w057494, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ← Affine.w777247, h3]
      exact congrArg (Affine.w155758 · ≫ _) (RingHom.ext h1).symm
    · rw [w292820, Category.assoc, pullback.lift_snd, ← Affine.w777247]
      exact congrArg Affine.w155758 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (Affine.w155758 (productMap ((Algebra.ofId K w456366).comp C.o)
    (AlgHom.id K w456366)).toRingHom ≫
      j ≫ w552870 h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id w456366) 0 _ ((Algebra.ofId K w456366).comp C.o).toRingHom (by
      simp) (by simp)
      (congrArg Complex.w860752 C.v433296), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (w765524.w560990 B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (Affine.w155758 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    w754642 (w768370 C.o fun a =>
      w902896 (n := w997497 A) C.o.toRingHom a 0) _ h0
        (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K w456366), ?_⟩
  rintro e _ _ rfl rfl u v hu w573381 z
  obtain ⟨L, M, l1, w079641, w166225⟩ := hc _ _ u (w657616 hu)
  obtain rfl := hu.deriv.unique w079641
  obtain ⟨-, c2⟩ := w628617 w166225
  obtain ⟨Z, z0, w617143, w020316, w209388⟩ := C.v768555 (w657616 hu)
  obtain ⟨Y, w223984, y2⟩ : ∃ Y : _ → C.S ⊗[K] w456366 →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K w456366)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, w617143 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have w501625 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← w223984, ← y2 x, ← map_mul]
    simp
  have w822701 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [w501625] using (w020316 a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have w253539 : Y 0 = e.comp (productMap ((Algebra.ofId K w456366).comp C.o)
    (AlgHom.id K w456366)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [w501625, z0]
      | add a b h k => simp only [map_add, h, k]
  have w372155 : ∀ᶠ x in 𝓝 0, (((w736953 h e rfl rfl).comp u) x).v036027 = Affine.w155758
    (Y x) ≫ j ≫ w552870 h :=
    w209388.mono fun x hx => key e _ _ _ (w223984 x) (y2 x) hx
  have hw : w790295 ((w736953 h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨w456038, w475049⟩ := w518429 _ w822701 (w372155.self_of_nhds ▸ hs) s
    exact ⟨(w456038.and w372155).mono fun x hx => hx.2 ▸ hx.1,
      w475049.congr_of_eventuallyEq (w372155.mono fun x hx => congrArg (w331436 · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.w499379 _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact w573381.mem)).2.hasFDerivAt
  refine ((w360214 w573381).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i =>
    ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.v412643 l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (w209388.mono fun x hx => by simp only [hx, C.w962292])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (w372155.mono fun x hx => congrArg (w331436 · b.U (b.t i)) hx), hc' i e _ Y w253539 y2 w822701,
      Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, w223984, ← k, w624375.v412643]

theorem w716161 {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H]
    [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤)
      (d : v106995.w073895 u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ :=
    Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end w403962.w864268.w552837

end

section
open w403962.v227629 w403962.w730371
namespace w403962.w864268.w552837

open Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : w982096} {A : w667230 K} {σ : K →+* ℂ} {V : A.X.left.Opens}

theorem w152865 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ w765524 A σ} (k : w420814 t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).v036027 ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).v036027 ⁻¹ᵁ V ∧
          p z = q z * w331436 (u z).v036027 V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).v036027 (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := w825750 (S := R) θ
  obtain ⟨r, w575353, hr⟩ := Metric.isOpen_iff.1 (k.w499379 U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) :=
    ⟨(Affine.w868758 (R := R) θ (u a).v036027 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self w575353) (Set.mem_univ x)))).choose⟩
  choose! Z w512847 using fun z (m : z ∈ Metric.ball a r) =>
    Affine.w868758 (R := R) θ (u z).v036027 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have w464246 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((w261537 (k.w499379 U s').1 (k.w499379 U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [w512847 z m]
        exact (w928111 h₁ _).2 s'
  refine ⟨r, w575353, fun b m v => ?_⟩
  obtain ⟨f, g, w085608, e⟩ := w785364 (S := R) θ (z₀ := Z b) (w512847 b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨w464246 g z n, w464246 f z n, fun q => w085608
    ((w464246 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [w512847 z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem w262348 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ w765524 A σ} (k : w420814 t u)
    (s : Γ(A.X.left, V)) :
      w732699.v620620.w052328 fun z => w331436 (u z).v036027 V s := by
  choose r w575353 h using w152865 k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).v036027 ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a),
    ⊤ ≤ (u b).v036027 ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (w575353 a))
  have c : closure {z | ⊤ ≤ (u z).v036027 ⁻¹ᵁ V} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, w575353 a, fun z q => by
      obtain ⟨b, w747348, w583709⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b w747348 w583709
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, w747348, w583709⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b w747348 w583709
  have := e a (Metric.mem_ball_self (w575353 a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (w575353 a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem w266452 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end w403962.w864268.w552837

end

section
open w403962.v227629 w403962.w730371 w403962.w732699
namespace w403962.w864268.w552837

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

variable {K : w982096} {A : w667230 K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type}
    [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ w765524 A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : w765524 A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem w031721 {x y : ι → ℂ} (h : v106995.w340282 x y) (i j : ι) :
    x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem w529784 {x y : ι → ℂ} (h : v106995.w340282 x y) (j : ι) :
    x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem w674975 (k : w420814 t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : v106995.w095989 π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : w765524 A σ, ⊤ ≤ Q.v036027 ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r =>
          w331436 Q.v036027 V (t r)) P = 0 := by
  classical
  have w293545 : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have w309973 : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp w293545) i
  have w464246 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    w261537 isOpen_univ (w309973 i).differentiableOn a trivial
  obtain ⟨C, hC, w443008⟩ := w266452 s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          w331436 (u z).v036027 V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          w331436 (u z).v036027 V (t r)) P = 0 := fun p => by
    refine w732699.v620620.w428357 (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact w732699.v620620.w911891 (w464246 p.1) (w464246 p.2)
      | some r => exact w262348 k (t r)
    · obtain ⟨y, hy, m⟩ := w443008 z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, w031721 b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, w031721 b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none =>
    exact (w464246 i z).continuousAt.div (w464246 j z).continuousAt ((w529784 b j).1 n)
  | some r =>
    exact ((k.w499379 V (t r)).2.differentiableAt ((k.w499379 V (t r)).1.mem_nhds hQ)).continuousAt

theorem w544990 (k : w420814 t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : v106995.w095989 π f)
    (e' : v106995.w095989 π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ}
      (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → v106995.w340282 (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, w765524.w560990 A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := w674975 k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ :=
    w732699.v620620.w678743 e'
    (m.comp (κ.comp ((w765524.w560990 A _ c').comp u)))
    (τ := fun z r => w331436 (u z).v036027 V (t r)) (analyticAt_pi_iff.2 fun j =>
      w261537 (k.w499379 V (t j)).1 (k.w499379 V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.w499379 V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := w928111 hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.w069986 (κ (w765524.w560990 A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (w529784 p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (w765524.w560990 A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (w031721 p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : w765524.w560990 A _ c' (u x) = Q := by
    rw [← hx, w432014 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply w765524.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.v036027 = _
    simp
  rw [← this]
  rfl

end w403962.w864268.w552837

end
