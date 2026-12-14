module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory

universe u

private lemma w760595 {X : Scheme.{u}} [IsIntegral X] (y : X.functionField) :
    w078076 (genericPoint X) y := by
  refine ⟨y, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom y = y
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

private lemma w993875 {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma w716761 {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U)) (y : X.functionField) :
    w078076 (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal,
        X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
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

private lemma w877636 {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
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

theorem w974879 : w641662 := by
  intro k _ V b q
  have hU : IsAffineOpen (V.w667821 b).1 := (V.w667821 b).2
  have hgen : genericPoint V.X ∈ (V.w667821 b).1 :=
    (V.w483615 b _).2 fun _ ↦ w760595 _
  have : Nonempty (V.w667821 b).1 := ⟨⟨_, hgen⟩⟩
  have hrange : ∀ y : V.K, y ∈ Set.range (V.X.germToFunctionField (V.w667821 b).1) ↔
      y ∈ Algebra.adjoin k (Set.range fun i ↦ V.coord i / V.coord b) :=
    fun y ↦ (w877636 hU y).trans (V.w663707 b y)
  let ψ : Γ(V.X, (V.w667821 b).1) →+*
      Algebra.adjoin k (Set.range fun i ↦ V.coord i / V.coord b) :=
    (V.X.germToFunctionField (V.w667821 b).1).hom.codRestrict _ fun f ↦ (hrange _).1 ⟨f, rfl⟩
  let p : PrimeSpectrum Γ(V.X, (V.w667821 b).1) := ⟨q.asIdeal.comap ψ, inferInstance⟩
  refine ⟨hU.fromSpec p, w993875 hU p, fun y ↦ ?_⟩
  rw [w716761 hU p y]
  constructor
  · rintro ⟨s, hs, hsy⟩
    obtain ⟨t, ht⟩ := (hrange s).2 s.2
    have hψ : ψ t = s := Subtype.ext ht
    refine ⟨t, fun h ↦ hs (by rw [← hψ]; exact Ideal.mem_comap.1 h), ?_⟩
    rw [show V.X.germToFunctionField (V.w667821 b).1 t = (s : V.K) from ht]
    exact (hrange _).2 hsy
  · rintro ⟨t, ht, w722735⟩
    exact ⟨ψ t, fun h ↦ ht (Ideal.mem_comap.2 h), (hrange _).1 w722735⟩

end w439130.V.w052580
