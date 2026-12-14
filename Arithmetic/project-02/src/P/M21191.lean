import P.M36826
import P.M19950
import P.M28098
import P.M46002

section

open w403962.w393261 w403962.v227629
namespace w403962.w732699.v935882

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : w982096}
  {e : w456366 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (w340506 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × w340506 (Fin g))}

structure w195558 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g →
    ℂ))
    (K : AddSubgroup (w340506 (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × w340506 (Fin g))) :
      Prop where
  sg : w021954 Ω
  w502884 : w513566 Λ
  le : K ≤ w872015 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ w872015 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  w499379 : ∀ x, ∃ q : (Fin g → ℂ) → v892385 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (w456002 4 Ω a b)) = c • q z

def w087443 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : w340506 (Fin g) →+ A)
    (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → v892385 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → w635763 Ω a' = z → ∃ c : ℂ,
      (fun b => σ (w456002 4 Ω a b)) = c • q z

structure w433223 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : w340506 (Fin g) →+ A)
    (φ : w581640 (e '' M) →* Module.End ℤ A) : Prop where
  sg : w021954 Ω
  ker : j.ker ≤ w872015 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ w872015 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset w456366, ∀ σ : w581640 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  w499379 : ∀ σ, w087443 Ω j σ.1 (φ σ)

structure w767805 {n : Type} [Fintype n] [DecidableEq n] (E : ℚ →
    w456366) (θ : w882018 n → w456366)
    (Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, w765458 E θ g.1 N U ∧ ∀ a : w882018 n,
    N • a ∈ w429632 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset w456366, ∀ g : w558530 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end w403962.w732699.v935882

end

section

section
open w403962.w864268
namespace w403962.w732699.v935882

open Filter Topology CategoryTheory AlgebraicGeometry w403962.w864268.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem w327245 {F : Type} [Field F] {n : ℕ} {A : w667230 F}
    (C : w624375 A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ w765524 A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left,
        W)),
        ⊤ ≤ (u z).v036027 ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).v036027 ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => w331436 (u x).v036027 W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, w430807⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = w864268.Complex.w619155 o ≫ C.θ := by
    rw [w430807, w864268.Complex.w013473, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := w717483 (n := n) o
  have w277002 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have w747348 : e₀.symm 0 = o := by rw [← w277002, e₀.left_inv a1]
  obtain ⟨e, e1, e2, w694113⟩ :
    ∃ e : OpenPartialHomeomorph (w864268.Complex.w189154 F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (w864268.Complex.w619155 w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = w864268.Complex.w619155 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (w864268.Complex.w565807 C.θ),
      ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (w864268.Complex.w565807
        C.θ), fun _ => rfl⟩
  have w464246 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : w864268.Complex.w189154 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ),
        (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      w864268.Complex.w619155 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (w864268.Complex.w619155 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z w512847 h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      w864268.Complex.w370375 C.θ h
      (congrArg w864268.Complex.w860752 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((w512847 (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div
        ((w512847 f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S
        (.X l))))).congr ?_
    filter_upwards [(w512847 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : w199379 e := ⟨e1, by rw [ho, e2, w277002], by
    simp only [w694113, w864268.Complex.w668480]
    refine w464246 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← w864268.Complex.w668480, Prod.fst_zero, Prod.snd_zero, w747348, ← ho,
          _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := w864268.Complex.w413835 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := w864268.Complex.w261818 A
  obtain ⟨u, u1, w780697, w991243, ⟨k, w456038, w475049, w303567⟩, -⟩ := w329098 hc hd
  have w614456 : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [w475049]; exact (a3 a).differentiableAt)
      w303567.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ w864268.Complex.w860752 (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ w864268.Complex.w860752 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x =>
          w331436 (w864268.Complex.w860752 (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := w864268.Complex.w871846 (u z).toMul
    have w501216 : ∀ᶠ x in 𝓝 0, w864268.Complex.w860752 (u (z + x)).toMul = Affine.w155758
      (productMap w (e₀.symm (k x))).toRingHom ≫
        w864268.Complex.w860752 ((w864268.Complex.w619155 includeLeft ≫ κ) *
          (w864268.Complex.w619155 includeRight ≫ C.θ)) := w456038.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, w694113, w864268.Complex.w668480]; rfl
    obtain ⟨w087246, w105579⟩ :=
      w518429 (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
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
    exact congrArg (w331436 · W s) hx
  exact ⟨u, u1, w780697, w991243, key⟩

end w403962.w732699.v935882

end

section
open w403962.w864268 w403962.w393261 w403962.v227629 w403962.w730781
namespace w403962.w732699.v935882

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : w982096}
  {e : w456366 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (w340506 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × w340506 (Fin g))}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj in
theorem w314294 {F k G J : Type} [Field F] [Field k] [IsAlgClosed k]
    [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : w507131 x) (ρ : w581640 (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : w231516
      (RingHom.id k) x) :
    ∃ (A : w667230 F) (c : w150003 A.X J) (Θ : w765524 A i ≃+ G), ∀ P,
      c.w511621 P.v036027 (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → w581640 (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have w942729 : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have w136914 : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := w942729 (f g.symm) a
    obtain ⟨v, -, w573381⟩ := w942729 (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← w573381]
    exact (g.apply_symm_apply _).symm.trans this
  have w743629 : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := w942729 (f g) (ρ (f g.symm) a)
      rwa [w136914] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ :=
    w104709 (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := w702852 X X
  obtain ⟨_, _⟩ := w702852 (X ⊗ X) X
  have w544947 : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      w070743 ((·.left) '' (Set.univ : Set (w475538 i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact w675366 _ T
  have w997294 := w903974 (k := F) law fun g a =>
    ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact w743629 g a.1
    · exact w743629 g a.2, by
    simpa only [← map_sub] using (w743629 g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := w521701 c (w544947 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (w879737 h₁ ![fst X X, snd X X] w997294 P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l =>
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := w942729 (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ :=
      w150003.w511621.v478784 c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.w690989.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := w235255 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => w309248 (w544947 X) fun P _ => e P) fun f g e =>
      w309248 (w544947 _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem w763314 {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : w932857 (RingHom.id ℂ) Λ X) :
    ∃ (A : w667230 ℂ) (c : w150003 A.X J) (u : E →+ w765524 A (RingHom.id ℂ)),
      Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.w511621 (u z).v036027 (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ :=
    w314294 (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.w341534 hy fun p d hp k => H p fun a c =>
        (w926304 hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, w456038⟩, b, d, w475049⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.w553203 ⟨_, c, w456038⟩ ⟨_, d, w475049⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, w042049⟩ := h.w727006 (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := w042049 fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.w690989.2 ⟨Units.mk0 d d0, e⟩

theorem w047942 (h : w021954 Ω) (k : ∀ a, w635763 Ω a ∈ Λ ↔
    a ∈ w872015 g) : w513566 Λ := by
  obtain ⟨P, hP⟩ := h.w643088
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by
        simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := w993689.1 ((k a).1 hz)
    have e' : ‖w099752 l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (w993689.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [w099752, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [w099752, Pi.single_apply]⟩

open CategoryTheory in
theorem w597733 (h : w021954 Ω) (σ : RingAut ℂ) :
    ∃ Λ G, w195558 Ω σ Λ (w872015 g) G := by
  obtain ⟨Λ, k, w420966⟩ := w987837 h
  obtain ⟨A, c, u₀, u1, rfl, w991243⟩ := w763314 w420966
  obtain ⟨P, hP⟩ := h.w643088
  obtain ⟨n, ⟨C⟩⟩ := w313078 A
  obtain ⟨u, hu, w456038, w475049, w303567⟩ := w327245 C (σ : ℂ →+* ℂ)
  let m := w765524.w560990 A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := w973172 A _ rfl
  have w066881 : Function.Surjective m := fun Q =>
    ⟨w765524.w560990 A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q,
      w765524.ext (by
      change w894328 _ ≫ w894328 _ ≫ Q.v036027 = Q.v036027
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (w236068 hu w456038 w475049 two_ne_zero).2
    have b := (w236068 (u := m.comp u₀) (w066881.comp u1)
      (km ▸ (w047942 h k).1)
      (km ▸ (w047942 h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : w340506 (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨w456038, w475049⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((w066881.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.w887413 (u x).v036027
  refine ⟨fun z b => w331436 (u z).v036027 (c.U j) (c.t j b), ?_⟩
  filter_upwards [(w303567 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (w303567 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).v036027 = w894328 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).v036027 :=
    congrArg w765524.v036027 e
  have := (e' ▸ (w991243 (P a)).map c (σ : ℂ →+* ℂ)).w667821 c j
  rw [h.w332979, ← hP]
  generalize w244397 _ = t
  refine ⟨σ t * σ (w638621 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end w403962.w732699.v935882

end

end
