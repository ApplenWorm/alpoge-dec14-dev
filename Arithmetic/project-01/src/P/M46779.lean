import P.M47675
import P.M57282

namespace w595962

open CategoryTheory AlgebraicGeometry w807688 w217432.w412742 MonObj Obj

variable {K : w870640} [NumberField K]

noncomputable abbrev w461946 (w : w793557 K) : ValuationSubring K := (w.valuation K).valuationSubring

def w531524 (A : w589644 K) (w : w793557 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (w461946 w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (w756521 (w461946 w).subtype)).mapGrp.obj G)

def w947985 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (w : w793557 K), w531524 A w → w966096 A w

noncomputable def v942309 {p : ℕ} [Fact p.Prime] (e : w340002 →+* PadicAlgCl p) : ValuationSubring w340002 :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem w584839 {p : ℕ} [Fact p.Prime] {e : w340002 →+* PadicAlgCl p} {z : w340002} : z ∈ v942309 e ↔ ‖e z‖ ≤ 1 := Iff.rfl

theorem w975684 {p : ℕ} [Fact p.Prime] {e : w340002 →+* PadicAlgCl p} {z : v942309 e} :
    z ∈ IsLocalRing.maximalIdeal (v942309 e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem w220763 {O : ValuationSubring K} {A : w589644 K} {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (w756521 O.subtype)).mapGrp.obj G) {R : ValuationSubring w340002} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K w340002).comp O.subtype) :
    ∃ j : (spec a ⟶ G.X) →* (spec (algebraMap K w340002) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : w340002 →+* w340002) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (w985940 ρ h ≫ x) = w985940 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (w756521 O.subtype)
  let κ : (Over.map (w756521 O.subtype)).obj (spec (algebraMap K w340002)) ⟶ spec a :=
    Over.homMk (w756521 R.subtype) ((w795110 _ _).symm.trans ((congrArg v657442 ha).trans (w795110 _ _)))
  have : IsDominant (w756521 R.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : spec a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (w756521 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = v657442 (R.subtype.comp a) := (Over.w P).trans ((Over.w κ).symm.trans (w795110 _ _).symm)
      obtain ⟨Q, hQ⟩ := v768555 G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := w818397 (Q ≫ G.X.hom)
      have w' : v657442 (R.subtype.comp a') = v657442 (R.subtype.comp a) := by
        rw [← w, hQ, w795110, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a := RingHom.ext fun z => R.subtype_injective (RingHom.congr_fun (w287040 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ w985940 ρ h = (Over.map _).map (w985940 g h') ≫ κ :=
      Over.OverMorphism.ext ((w795110 _ _).symm.trans ((congrArg v657442 e).trans (w795110 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem w150752 : w947985 := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [w963085, pow_one] at hg
  have hw : w = w217432.w711555.v113605 (E.e.comp (algebraMap K w340002)) := by
    ext z
    exact E.above z
  let a : w461946 w →+* v942309 E.e := ((algebraMap K w340002).comp (w461946 w).subtype).codRestrict _ fun z =>
    (w217432.w711555.w480797 (E.e.comp (algebraMap K w340002))).1 (hw ▸ z.2)
  let ρ : v942309 E.e →+* v942309 E.e := ((g.1 : w340002 →+* w340002).comp (v942309 E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (w584839.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, w020667⟩, nat⟩ := w220763 φ (a := a) rfl
  obtain ⟨x, hx⟩ := w020667 P.hom
  have e : j (w985940 ρ hρ ≫ x / x) = (g • P - P).hom := by
    rw [map_div, nat ρ g.1 hρ (w815726 g) rfl, hx]
    rfl
  have one := w209456 (P := w985940 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using w975684.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((w795110 _ _).symm.trans (congrArg v657442 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (w975684.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end w595962
