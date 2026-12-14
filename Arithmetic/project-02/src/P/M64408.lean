import P.M74193
import P.M26622
import P.M15162

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial w387988.w430892 w864268

noncomputable section

variable {K : w186652} (G : w167906 K)

instance w253653 : IsCommMonObj G.X := G.comm

namespace w932056

abbrev w300491 (R : Type) [CommRing R] [Algebra K R] : Type := Over.mk (w756521 (algebraMap K R)) ⟶ G.X

variable {G} {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def w535413 (f : R →ₐ[K] S) : w300491 G R →* w300491 G S where
  toFun P := w189154 f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

variable (G) in
def w885907 (R : Type) [CommRing R] [Algebra K R] : w300491 G R →* G.base.v294081 (algebraMap K R) where
  toFun P := P ≫ G.proj.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' P Q := MonObj.mul_comp _ _ _

theorem v768555 (P : G.base.v294081 (algebraMap K R)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ Q : w300491 G (Localization.Away f),
      Q ≫ G.proj.hom.hom = w189154 (IsScalarTower.toAlgHom K R (Localization.Away f)) ≫ P := by
  classical
  choose U sec hxU w114966 using G.w742584
  choose I hI using fun x => w858135 P.left (U x)
  refine ⟨⋃ x, (I x : Set R), ?_, fun f hf => ?_⟩
  · by_contra w713276
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
    letI : Field (R ⧸ M) := Ideal.Quotient.field M
    have : Subsingleton (Spec (.of (R ⧸ M))) := inferInstanceAs (Subsingleton (PrimeSpectrum (R ⧸ M)))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of (R ⧸ M))) := inferInstanceAs (Nonempty (PrimeSpectrum (R ⧸ M)))
    have htop : ⊤ ≤ (w756521 (Ideal.Quotient.mk M) ≫ P.left) ⁻¹ᵁ U ((w756521 (Ideal.Quotient.mk M) ≫ P.left) x₀) := by
      intro y _
      rw [Subsingleton.elim y x₀]
      exact hxU _
    have h1 := (hI _ (R ⧸ M) (Ideal.Quotient.mk M)).1 htop
    have h2 : (I ((w756521 (Ideal.Quotient.mk M) ≫ P.left) x₀) : Set R) ⊆ M := fun a ha =>
      hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨_, ha⟩))
    have h3 := Ideal.map_mono (f := Ideal.Quotient.mk M) h2
    rw [Ideal.map_quotient_self, h1] at h3
    exact top_ne_bot (le_bot_iff.1 h3)
  · obtain ⟨x, hfx⟩ := Set.mem_iUnion.1 hf
    have htop : ⊤ ≤ (w756521 (algebraMap R (Localization.Away f)) ≫ P.left) ⁻¹ᵁ U x :=
      (hI x _ (algebraMap R (Localization.Away f))).2 (Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ hfx) (IsLocalization.Away.algebraMap_isUnit f))
    have hrange : Set.range (w756521 (algebraMap R (Localization.Away f)) ≫ P.left) ⊆ Set.range (U x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact htop trivial
    have hgs : IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x ≫ G.proj.hom.hom.left =
        w756521 (algebraMap R (Localization.Away f)) ≫ P.left := by
      rw [w114966, IsOpenImmersion.lift_fac]
    refine ⟨Over.homMk (IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x) ?_, ?_⟩
    · simp only [Over.mk_hom]
      rw [← Over.w G.proj.hom.hom, Category.assoc, reassoc_of% hgs, Over.w P]
      simp only [Over.mk_hom, w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, w189154, Category.assoc, IsScalarTower.coe_toAlgHom]
      exact hgs

variable {r n : ℕ} (c : G.base.w874488 (r + 1)) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
  (w573381 : ∀ i k, c.w288685 k (ρ i) = 0)
  (hk : ∀ k q, c.w288685 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
    (∀ i, aeval x (ρ i) = 0) → aeval x q = 0)

variable (G) in
def v832068 : w436414 (w009201 c ρ w573381 hk) G.t where
  w300491 R _ _ := Additive (w300491 G R)
  group R _ _ := inferInstance
  map f := (w535413 f).toAdditive
  map_id P := by
    change w189154 (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [w378795, Category.id_comp]
  map_map f f' P := by
    change w189154 f' ≫ w189154 f ≫ Additive.toMul P = w189154 (f'.comp f) ≫ Additive.toMul P
    rw [w405860, Category.assoc]
  proj := (w885907 G _).toAdditive
  proj_map f P := by
    change (w189154 f ≫ Additive.toMul P) ≫ G.proj.hom.hom = w189154 f ≫ Additive.toMul P ≫ G.proj.hom.hom
    rw [Category.assoc]
  w208618 := (G.w208618 _).toAdditive
  w365817 {R S} _ _ _ _ f u := by
    change w189154 f ≫ G.w208618 _ u = G.w208618 _ fun j => Units.map (f : R →* S) (u j)
    have h := G.w690486 (algebraMap K R) (f : R →+* S) u
    have key : ∀ i : K →+* S, i = algebraMap K S → ∀ v, (G.w208618 i v).left = (G.w208618 (algebraMap K S) v).left := by
      rintro _ rfl _
      rfl
    rw [key _ (AlgHom.comp_algebraMap f)] at h
    apply Over.OverMorphism.ext
    simp only [w189154, Over.comp_left, Over.homMk_left]
    exact h.symm
  w722683 {R} _ _ _ _ h := G.w722683 (algebraMap K R) h
  exact {R} _ _ P := (G.exact (algebraMap K R) (Additive.toMul P)).trans
    ⟨fun ⟨u, hu⟩ => ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ => ⟨u.toMul, hu⟩⟩
  lift P := by
    obtain ⟨s, hs, h⟩ := v768555 (Additive.toMul P)
    exact ⟨s, hs, fun f hf => (h f hf).imp fun Q hQ => hQ⟩

end w932056

open w932056 in
theorem w352004 : w932056 := by
  intro w331879 K _ G
  obtain ⟨m, ⟨c⟩⟩ := w331879 K G.base
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (w630365.w827606.v915263 c)
  obtain ⟨n, ρ, hh, w573381, hk⟩ := w340495 c
  exact ⟨r, n, ρ, w009201 c ρ w573381 hk, v832068 G c ρ w573381 hk, fun R _ _ => AddEquiv.refl _, hh,
    fun _ => trivial, fun R S _ _ _ _ f P => rfl⟩

end

end w630365.w167906
