import Mathlib.AlgebraicGeometry.SpreadingOut
import P.M91464
import P.M04867

section

section
open w403962.w393261 w403962.v227629 w403962.w732699
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {e : w456366 →+* ℂ} {ε : ℚ → w456366} {g : ℕ}

abbrev w967473 (A : w667230 K) (e : w456366 →+* ℂ) :=
  w765524 A (e.comp (algebraMap K w456366))

abbrev w615280 (A : w667230 K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    w967473 A e →+ w967473 A e :=
  w765524.w560990 A (σ : ℂ →+* ℂ) (w851199 h)

structure w567798 (A : w667230 K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : w340506 (Fin g) →+ w967473 A e) : Prop where
  dim : w997497 A = g
  sg : w021954 Ω
  ker : j.ker ≤ w872015 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ w872015 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    w420814 t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ w635763 Ω a)

structure w054684 (A : w667230 K) (X : w366926 M e ε (Fin g))
    (π : w882018 (Fin g) →+ w316265 A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ w429632 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ w429632 _, π (m • l) = 0
  w069986 : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  w670872 : ∀ (γ : w558530 M) (σ : w558530 K), σ.1 = γ.1 → ∀ a a' : w882018 (Fin g),
    σ • π a = π a' → X.Φ γ a = a'
  w464246 : ∃ j, w567798 A X.Ω j ∧ ∀ a, w765524.w560990 A e rfl (π a) = j (w940000 a)

end w403962.w864268.w552837

end

end

section
open w403962.v724242 w403962.v227629
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w403962.w864268.w552837

variable {K F M M' : w982096} {A : w667230 K} {B : w667230 F} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev w209709 (A : w440208 K) : w667230 K := ⟨A.X, A.grp, A.proper, A.integral⟩

end w403962.w864268.w552837

end

end

section
open w403962.v227629 w403962.w732699
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w403962.w864268.w552837

variable {K F M M' : w982096} {A : w667230 K} {B : w667230 F} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : w340506 (Fin g) →+ w967473 A e}
  {j' : w340506 (Fin g') →+ w967473 B e} {X : w366926 M e ε (Fin g)}
    {Y : w366926 M' e ε (Fin g')}
  {π : w882018 (Fin g) →+ w316265 A} {π' : w882018 (Fin g') →+ w316265 B}

theorem w467522 (h : w054684 A X π) (a) :
    ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := w123647 a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end w403962.w864268.w552837

end

end

end

section

section
open w403962.v227629 w403962.w732699
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w403962.w864268.w552837

variable {K F M M' : w982096} {A : w667230 K} {B : w667230 F} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : w340506 (Fin g) →+ w967473 A e}
  {j' : w340506 (Fin g') →+ w967473 B e} {X : w366926 M e ε (Fin g)}
    {Y : w366926 M' e ε (Fin g')}
  {π : w882018 (Fin g) →+ w316265 A} {π' : w882018 (Fin g') →+ w316265 B}
section
open Limits MonObj

private theorem w887265 {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z)
    {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = w894328 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by
    rw [w894328, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

private theorem w499214 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : w894328 a = w894328 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem w370642 {L : Type} [Field L] (i : L →+* ℂ) : Epi (w894328 i) := by
  have : Flat (w894328 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (w894328 i) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

private theorem w342183 {Z : Scheme.{0}} {L : Type} [Field L]
    (i : L →+* ℂ)
    (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → w894328 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, w894328 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := w887265 y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using w618520 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, w261056] at this
      exact RingHom.congr_fun (w499214 this) r
  refine ⟨w894328 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ,
    ?_⟩
  rw [← Category.assoc, w261056]
  exact congrArg (w894328 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

private theorem w859432 {W : Scheme.{0}} [IsIntegral W]
    (t : W ⟶ Spec (.of w456366))
    [LocallyOfFiniteType t]
    (e : w456366 →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (w894328 i ≫ W.fromSpecStalk _) ≫ t = w894328 e ∧
        IsDominant (w894328 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, w894328 (σ : ℂ →+* ℂ) ≫ w894328 i ≫ W.fromSpecStalk _ = ξ := by
  have := w240928
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of w456366), ⊤) :=
      (Scheme.ΓSpecIso (.of w456366)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of w456366), ⊤)) :=
      Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := w001053 e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have w674330 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((w674330 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact w261056 (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := w205222 (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, w261056, ← hb]
    exact congrArg (w894328 · ≫ _) (RingHom.ext (g := b.hom) hσ)

private theorem w044278 {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (w617143 : ∀ i, ζ i ≫ C.f i = ξ) (w020316 : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have w733344 := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (w617143 P).trans (w617143 P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, w617143]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, w020316, w020316]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% w733344 P, w], w733344⟩

def w062451 {T : Scheme.{0}} (t : T ⟶ Spec (.of w456366)) (P : w316265 A) :
    Over.mk (t ≫ w894328 (algebraMap K w456366)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ w475538 (algebraMap K w456366)) ≫ P.w361092

private theorem w631936 {T : Scheme.{0}} {t : T ⟶ Spec (.of w456366)} {R : Type}
    [CommRing R] {c : w456366 →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = w894328 c) {a}
      (ha : c.comp (algebraMap K w456366) = a)
    (x : Over.mk (t ≫ w894328 (algebraMap K w456366)) ⟶ A.X) {Q : w765524 A a}
      (h : s ≫ x.left = Q.v036027)
    (P : w316265 A) :
      s ≫ (x * w062451 t P).left = (Q + w765524.w560990 A c ha P).v036027 := by
  have := MonObj.comp_mul (w302055 t ha s hs) x (w062451 t P)
  rw [show w302055 t ha s hs ≫ x = Q.w361092 from Over.OverMorphism.ext h,
    show w302055 t ha s hs ≫ w062451 t P = (w765524.w560990 A c ha P).w361092
      from Over.OverMorphism.ext
      ((Category.assoc s t P.v036027).symm.trans (congrArg (· ≫ P.v036027) hs))] at this
  exact congrArg CommaMorphism.left this

private theorem w179293 (P : w316265 A) :
    w765524.w560990 A (RingHom.id w456366) (w047455 K) P = P :=
  w765524.ext ((congrArg (· ≫ P.v036027) (w825405 w456366)).trans
    (Category.id_comp _))

def v038126 (P : w316265 A) : w510644 A ⟶ w510644 A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * w062451
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem w257751 (P : w316265 A) :
    v038126 P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem w399014 {R : Type} [CommRing R] {c : w456366 →+* R} {a}
    (ha : c.comp (algebraMap K w456366) = a) (Q : w765524 A a) (P : w316265 A) :
    w795208 c ha Q ≫ v038126 P = w795208 c ha (Q + w765524.w560990 A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, v038126, pullback.lift_fst, w057494]
      exact w631936 (w292820 _ _ _) ha _ (w057494 _ _ _) P)
  (by rw [Category.assoc, w257751, w292820, w292820])

private theorem w166721 {P Q : w316265 A} (h : P + Q = 0) :
    v038126 P ≫ v038126 Q = 𝟙 _ := pullback.hom_ext
  (w307366 (by
    simp only [Category.assoc, pullback.condition, w257751_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, w399014_assoc, w399014_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, w257751, w257751, Category.id_comp])

instance (P : w316265 A) : IsIso (v038126 P) :=
  ⟨v038126 (-P), w166721 (add_neg_cancel P),
    w166721 (neg_add_cancel P)⟩

private theorem w745305 {R : Type} [CommRing R] {c : w456366 →+* R} {a}
    (ha : c.comp (algebraMap K w456366) = a)
    {s : Spec (.of R) ⟶ w510644 A} (hs : s ≫ pullback.snd _ _ = w894328 c) :
      ∃ Q, s = w795208 c ha Q :=
  ⟨w696867 (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, w261056, ha]),
    pullback.hom_ext (by rw [w057494]; rfl) (by rw [w292820, hs])⟩

theorem w181650 (f : w967473 A e →+ w967473 B e)
    (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (w615280 A (fun z _ => k z) Q) = w615280 B (fun z _ => k z) (f Q)) :
    ∃ φ : w316265 A →+ w316265 B, w480440 φ ∧ ∀ P,
      w765524.w560990 B e rfl (φ P) = f (w765524.w560990 A e rfl P) := by
  have := w370642 e
  choose φ hφ using fun P : w316265 A => show ∃ R,
    w765524.w560990 B e rfl R = f (w765524.w560990 A e rfl P) by
    obtain ⟨y, hy⟩ :=
      w342183 e (f (w765524.w560990 A e rfl P)).v036027 fun σ
      k => congrArg w765524.v036027
      ((h σ k _).symm.trans (congrArg f (w432014 (RingHom.ext k) _ _ rfl P)))
    exact ⟨w696867 y (by
      rw [← cancel_epi (w894328 e), reassoc_of% hy, w009796,
        w261056]),
      w765524.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => w973172 B e rfl (by
    simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, w674330, w399631, w514551⟩ := w859432 (pullback.snd _ _ : w510644 A ⟶ _) e
  obtain ⟨Q, hQ⟩ := w745305 rfl w674330
  have mv : ∀ (σ : RingAut ℂ) R,
    w894328 (σ : ℂ →+* ℂ) ≫ w795208 e rfl Q = w795208 e rfl R →
      w894328 (σ : ℂ →+* ℂ) ≫ (f Q).v036027 = (f R).v036027 := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, w292820, w057494, w261056] at k k'
    exact congrArg w765524.v036027
      ((h σ (RingHom.congr_fun (w499214 k)) Q).symm.trans
      (congrArg f (w765524.ext k')))
  obtain ⟨y, hy⟩ := w342183 i (f Q).v036027 fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, w261056, RingHom.ext (f := RingHom.comp _ i) k])
  have := w370642 i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : w510644 A ⟶ _) ≫ w894328 (algebraMap F w456366)) B.X.hom
      (x := genericPoint _) y
    ((cancel_epi (w894328 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, w009796, ← w261056, ← w674330, Category.assoc,
        Category.assoc])))
  obtain ⟨ξ, n1, w570428⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = w795208 e rfl Q ∧
    ξ ≫ ρ = (f Q).v036027 :=
    ⟨w894328 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at w399631 w514551
  let t := U.ι ≫ (pullback.snd _ _ : w510644 A ⟶ _)
  let r : Over.mk (t ≫ w894328 (algebraMap F w456366)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (w510644 A) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : w510644 A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = w894328 (RingHom.id w456366) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (w825405 w456366).symm⟩
  obtain ⟨P₀, h₀⟩ :=
    w745305 (w047455 K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ v038126 (P - P₀) = w795208 _ (w047455 K) P :=
    fun P => by
    rw [reassoc_of% h₀, w399014, w179293, add_sub_cancel]
  let R₀ : w316265 B := w152342 (w302055 t (w047455 F) s hs ≫ r)
  let C : (w510644 A).OpenCover := Scheme.Cover.mkOfCovers (w316265 A) (fun _ => U)
    (fun P => U.ι ≫ v038126 (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, w617143, w020316⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ v038126 (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := w745305 (w047455 K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : w510644 A ⟶ _) z w020316).trans
          (w825405 w456366).symm)
      refine w617143 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint w456366), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ w617143 w020316 using fun P : w316265 A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ v038126 (P - P₀) = w795208 e rfl Q ∧ ζ ≫ (r * w062451 t (φ P - R₀)).left =
        (f Q + f (w765524.w560990 A e rfl P₀) - w765524.w560990 B e rfl R₀).v036027 by
    obtain ⟨σ, hσ⟩ := w514551 (w795208 e rfl Q ≫ v038126 (P₀ - P)) inferInstance
    refine ⟨w894328 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, w166721 (by
        abel), Category.comp_id], ?_⟩
    rw [w399014] at hσ
    refine (w631936 (c := e) (by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, w292820]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ w570428).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ :=
    w044278 C (fun P => (r * w062451 t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ w894328 (algebraMap F w456366)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ v038126 _) ≫ _
      rw [Category.assoc, Category.assoc, w257751_assoc])) ζ w617143 w020316
  refine ⟨G, g1, fun P q w087246 w105579 => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ v038126 (P - P₀) := (pullback.hom_ext (by rw [w087246, w057494])
    (by rw [w105579, w292820, w825405])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (w631936 hs (w047455 F) r
    (Q := R₀) rfl _).symm
  rw [w179293, add_sub_cancel]
  rfl

end

end w403962.w864268.w552837

end

end

section
open w403962.w393261 w403962.v227629 w403962.w732699
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w403962.w864268.w552837

variable {K F M M' : w982096} {A : w667230 K} {B : w667230 F} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : w340506 (Fin g) →+ w967473 A e}
  {j' : w340506 (Fin g') →+ w967473 B e} {X : w366926 M e ε (Fin g)}
    {Y : w366926 M' e ε (Fin g')}
  {π : w882018 (Fin g) →+ w316265 A} {π' : w882018 (Fin g') →+ w316265 B}

theorem w028156 {φ : w316265 A →+ w316265 B}
    (k : w480440 φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  let e : w456366 →+* ℂ := (IsAlgClosed.lift : w456366 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := w594897 K A
  obtain ⟨b⟩ := w594897 F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K w456366))
  obtain ⟨v, w573381⟩ := b.exp (e.comp (algebraMap F w456366))
  obtain ⟨J, w513829⟩ := w421622 k a b
  replace w513829 := w513829 e _ _ rfl rfl u v hu w573381
  have d := (w971646 _ _ _ _ _ _ w573381).1
  have l := w716161 (w971646 _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ :=
        w653375
        (w358375 w600479) rfl m₀.ne' q
      rw [mulVecLin_apply, ← w513829, ← hP, w757386, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, w973172 A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => w973172 B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (w765524.w560990 A e rfl P)
  rw [← w757386 k rfl rfl, ← hx, w513829, ← mulVecLin_apply, l]
  simp

end w403962.w864268.w552837

end

end

end
