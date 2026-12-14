module
public import P.M69096

@[expose] public section

namespace w439130.v875870
open AlgebraicGeometry CategoryTheory w439130.V.w052580

section Scheme
variable {X : Scheme.{0}} [IsIntegral X]

noncomputable def w461946 (x : X) : Subring X.functionField := (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem w956529 {x : X} {f : X.functionField} : f ∈ w461946 x ↔ w078076 x f := Iff.rfl

theorem w860346 (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem w760595 (f : X.functionField) : w078076 (genericPoint X) f := by
  refine ⟨f, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom f = f
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem w972705 {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, hx⟩

theorem w911687 {x : X} {f : X.functionField} (hf : w078076 x f) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, w078076 y f := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact ⟨U, hU, fun y hy => ⟨X.presheaf.germ U y hy s, (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy s).trans
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hU s).symm⟩⟩

omit [IsIntegral X] in
theorem w993875 {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

theorem w716761 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U))
    (y : X.functionField) : w078076 (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := w993875 hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

theorem w877636 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, w078076 x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f,
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra w713276
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I w713276
      obtain ⟨s, hs, hsy⟩ := (w716761 hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (w993875 hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

end Scheme

namespace w667230
variable {k : Type} [Field k] {V : w667230 k} {x : V.X} {f g : V.K}

theorem w956822 (x : V.X) (c : k) : w078076 x (algebraMap k V.K c) := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq]
  exact ⟨V.X.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c),
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial _⟩

theorem w617021 {s : Set V.K} (hs : ∀ y ∈ s, w078076 x y) (hf : f ∈ Algebra.adjoin k s) :
    w078076 x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap c => exact w956822 x c
  | add _ _ _ _ ha hb => exact (w461946 x).add_mem ha hb
  | mul _ _ _ _ ha hb => exact (w461946 x).mul_mem ha hb

theorem w151150 {a : V.X.presheaf.stalk x} : w784698 x (algebraMap _ V.K a) ↔ IsUnit a := by
  constructor
  · rintro ⟨h₀, -, b, hb⟩
    exact IsUnit.of_mul_eq_one b (w860346 x (by rw [map_mul, hb, mul_inv_cancel₀ h₀, map_one]))
  · rintro ⟨u, rfl⟩
    exact ⟨(u.isUnit.map _).ne_zero, ⟨_, rfl⟩, ↑u⁻¹, by simp⟩

theorem w784698.mul (hf : w784698 x f) (hg : w784698 x g) : w784698 x (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, (w461946 x).mul_mem hf.2.1 hg.2.1, mul_inv f g ▸ (w461946 x).mul_mem hf.2.2 hg.2.2⟩

theorem w784698.v308409 (hf : w784698 x f) : w784698 x f⁻¹ := ⟨inv_ne_zero hf.1, hf.2.2, (inv_inv f).symm ▸ hf.2.1⟩

theorem v211053.w707000 (D : V.v211053) (x : V.X) : D.eqn x ≠ 0 := by
  obtain ⟨U, hx, h⟩ := D.locally x
  exact fun h₀ => (h x hx).1 (by rw [h₀, zero_div])

namespace v294081
variable {F : Type} [Field F] [Algebra k F] (P : V.v294081 F)

theorem w118507 (a : V.X.presheaf.stalk P.pt) : P.v080867 (algebraMap _ V.K a) = P.eval a :=
  (w860346 P.pt).extend_apply _ _ a

theorem v728586 (c : k) : P.v080867 (algebraMap k V.K c) = algebraMap k F c := by
  obtain ⟨a, ha⟩ := w956822 P.pt c
  rw [← ha, w118507, P.eval_const c a ha]

theorem w127389 (hf : w078076 P.pt f) (hg : w078076 P.pt g) : P.v080867 (f + g) = P.v080867 f + P.v080867 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_add, w118507, w118507, w118507, map_add]

theorem w289981 (hf : w078076 P.pt f) (hg : w078076 P.pt g) : P.v080867 (f * g) = P.v080867 f * P.v080867 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_mul, w118507, w118507, w118507, map_mul]

theorem w603097 : P.v080867 f ≠ 0 ↔ w784698 P.pt f := by
  by_cases hf : w078076 P.pt f
  · obtain ⟨a, rfl⟩ := hf
    have := P.isLocalHom
    rw [w118507, w151150, ← isUnit_iff_ne_zero, isUnit_map_iff]
  · exact ⟨fun h => absurd (Function.extend_apply' _ _ _ hf) h, fun h => absurd h.2.1 hf⟩

theorem w196657 (hf : w784698 P.pt f) : P.v080867 f⁻¹ = (P.v080867 f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.w289981 hf.2.2 hf.2.1, inv_mul_cancel₀ hf.1, ← map_one (algebraMap k V.K), v728586, map_one]
end v294081
end w667230

theorem w032380.w733639 {k K ι : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {O : ValuationSubring K} {t : ι → K} (h : w032380 O t) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h.2 j
  | algebraMap c =>
    let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by simpa using h.1 q
    have hc : IsIntegral O (algebraMap k K c) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    exact hy ▸ y.2
  | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
  | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb

end w439130.v875870
