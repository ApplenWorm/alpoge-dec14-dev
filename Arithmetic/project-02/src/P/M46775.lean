import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry v861911 w919280 IntermediateField Polynomial

theorem w901132.top {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    (W : ValuationSubring F) (o : Over K W) (ψ : W →+* L) (c : ∀ a, ψ ⟨_, o a⟩ = algebraMap K L a)
    (u : ∀ f, ψ f ≠ 0 → f.1⁻¹ ∈ W) (s : ∀ f : F, Transcendental K f → FiniteDimensional K⟮f⟯ F) (f : W)
    (h : Transcendental K (ψ f)) : W = ⊤ := by
  have P : ∀ p : K[X], ∃ g : W, g.1 = aeval f.1 p ∧ ψ g = aeval (ψ f) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨g, h1, h2⟩ := hp
      obtain ⟨g', w456038, w475049⟩ := hq
      exact ⟨g + g', by rw [map_add, ← h1, ← w456038]; rfl, by rw [map_add, map_add, h2, w475049]⟩
    | monomial n a => exact ⟨⟨_, o a⟩ * f ^ n, by rw [aeval_monomial]; rfl, by rw [aeval_monomial, map_mul, map_pow, c]⟩
  have := s f.1 fun ⟨p, n, e⟩ => by
    obtain ⟨g, h1, h2⟩ := P p
    exact h ⟨p, n, by rw [← h2, show g = 0 from Subtype.ext (h1.trans e), map_zero]⟩
  have le : ∀ g : K⟮f.1⟯, algebraMap _ F g ∈ W := fun g => by
    obtain ⟨p, q, e⟩ := (mem_adjoin_simple_iff K g.1).1 g.2
    obtain ⟨p', h1, -⟩ := P p
    obtain ⟨q', w456038, w475049⟩ := P q
    change g.1 ∈ W
    by_cases n : q = 0
    · simp [e, n]
    · rw [e, ← h1, ← w456038, div_eq_mul_inv]
      exact mul_mem p'.2 (u q' fun z => h ⟨q, n, w475049 ▸ z⟩)
  let _ : Algebra K⟮f.1⟯ W := ((algebraMap _ F).codRestrict W le).toAlgebra
  have : IsScalarTower K⟮f.1⟯ W F := .of_algebraMap_eq' rfl
  refine top_le_iff.1 fun g _ => ?_
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W)).1 (IsIntegral.of_finite K⟮f.1⟯ g).tower_top
  exact y.2

theorem w901132 : w043027 := by
  intro b Φ K L _ _ _ _ t q ⟨h1, h2, h3, h4⟩
  obtain ⟨φ, rfl⟩ := b.w986430 Φ K t h4
  obtain ⟨l, rfl, w079641⟩ : ∃ l, l ≫ φ.i = q ∧ l ≫ φ.C.hom = spec (algebraMap K L) :=
    ⟨φ.isPullback.lift q _ h1, φ.isPullback.lift_fst _ _ _, φ.isPullback.lift_snd _ _ _⟩
  obtain ⟨r1, r2⟩ := b.w513425 _ _ φ.i
  obtain ⟨one, e, he⟩ := b.w878208 K φ.C
  obtain ⟨⟨ψ, v1, v2⟩, v3, -⟩ := b.w253152 φ.C.X L l
  have c : ∀ a, v230335 l (algebraMap K φ.C.field a) (algebraMap K L a) := fun a => by
    have := (((b.w660601 φ.C.X ⊤ L).1 l).2.2 _ φ.C.hom ⊤ le_rfl ((Scheme.ΓSpecIso (.of K)).inv a)
      (algebraMap K L a) trivial).2 (by
        rw [w079641]
        exact ⟨trivial, (ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo_Spec
          (CommRingCat.ofHom (algebraMap K L))) _).trans
            (congrArg (algebraMap K L) ((Scheme.ΓSpecIso (.of K)).inv_hom_id_apply a))⟩)
    rw [show φ.C.hom.appLE ⊤ ⊤ le_rfl = φ.C.hom.appTop from φ.C.hom.appLE_eq_app] at this
    exact (v3 ⊤ trivial _ _ trivial).2 this
  have R : ∀ f z, v230335 (l ≫ φ.i) f z → ∃ f', v230335 φ.q f f' ∧ v230335 l f' z := fun f z h => by
    obtain ⟨f', w456038, -, -, w475049⟩ := r2 (v586620 l) f (h.imp fun _ e => e.1)
    exact ⟨f', w456038, (w475049 L l z rfl).1 h⟩
  have top : (e (v586620 l)).1 = ⊤ := by
    obtain ⟨z, ⟨f, hf⟩, hz⟩ : ∃ z ∈ v157218 (l ≫ φ.i), Transcendental K z := by
      by_contra! n
      have := isAlgebraic_adjoin fun z hz => (not_not.1 (n z hz)).isIntegral
      obtain ⟨x, hx⟩ := h3.transcendental
      exact hx (isAlgebraic_iff.1 (this.isAlgebraic ⟨x, h2 ▸ mem_top⟩))
    obtain ⟨f', -, k⟩ := R f z hf
    obtain ⟨m, rfl⟩ := (v1 _ _).1 k
    exact w901132.top _ (e _).2 (ψ.comp (Subring.inclusion (he _).1.le)) (fun a => ((v1 _ _).1 (c a)).2)
      (fun f n => (he _).1.ge ((v2 _).1 n).2.2) (b.w572472 K _ one).1 ⟨f', (he _).1.ge m⟩ hz
  have gen : v586620 l = genericPoint φ.C.X :=
    e.injective (Subtype.ext (top.trans (by_contra fun h => ((he _).2 (Ne.symm h)).2 rfl)))
  have all : ∀ f, f ∈ w461946 (v586620 l) := fun f => (he _).1.le (by rw [top]; trivial)
  let ε : φ.C.field →ₐ[K] L :=
    { ψ.comp ((RingHom.id _).codRestrict _ all) with commutes' := fun a => ((v1 _ _).1 (c a)).2 }
  have R' : ∀ f z, v230335 (l ≫ φ.i) f z → ∃ f', v230335 φ.q f f' ∧ ε f' = z := fun f z h =>
    (R f z h).imp fun f' k => ⟨k.1, ((v1 _ _).1 k.2).2⟩
  have w069986 : Function.Surjective ε := fun z => (h2.ge.trans ((adjoin_le_iff (T := ε.fieldRange)).2
    fun z ⟨f, hf⟩ => (R' f z hf).imp fun _ k => k.2)) mem_top
  refine ⟨φ, .ofBijective ε ⟨ε.injective, w069986⟩, rfl, ?_⟩
  obtain ⟨u, u'⟩ := (b.w253152 Φ.X _ φ.q).2.2 L ε
  have e : v586620 (l ≫ φ.i) = v586620 (spec (ε : φ.C.field →+* L) ≫ φ.q) := (congrArg φ.i gen).trans (u.trans r1).symm
  obtain ⟨V, hV, m, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (v586620 (l ≫ φ.i)))
  have g : genericPoint Φ.X ∈ V := (genericPoint_specializes _).mem_open V.2 m
  obtain ⟨χ, hχ⟩ := ((b.w660601 Φ.X V L).1 _).1 m
  have k : ∀ a, w868817 (l ≫ φ.i) a (χ a) := fun a => ((hχ a).1 _).2 rfl
  exact ((b.w660601 Φ.X V L).2 hV χ).unique k fun a => ((b.w253152 Φ.X L _).2.1 V g a _ (e ▸ m)).1
    ((u' _ _).2 (R' _ _ (((b.w253152 Φ.X L _).2.1 V g a _ m).2 (k a))))

end w439130.w285463.v296206
