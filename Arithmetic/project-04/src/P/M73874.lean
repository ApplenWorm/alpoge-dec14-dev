module
public import P.M62110
public import P.M62924

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing w439130.V.w052580

namespace w439130.v875870.w825710

variable {X : Scheme.{0}} [IsIntegral X]

private theorem w756488 {U : X.Opens} [Nonempty U] (b : Γ(X, U))
    {x : X} (hx : x ∈ U) : w078076 x (X.germToFunctionField U b) :=
  ⟨X.presheaf.germ U x hx b, Scheme.algebraMap_germ_eq_germToFunctionField X hx b⟩

private def w389730 {U : X.Opens} [Nonempty U] (O : ValuationSubring X.functionField)
    (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O) : PrimeSpectrum Γ(X, U) :=
  ⟨(maximalIdeal O).comap ((X.germToFunctionField U).hom.codRestrict O.toSubring hO),
    Ideal.comap_isPrime _ _⟩

private theorem w723444 {U : X.Opens} [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (b : Γ(X, U)) :
    b ∈ (w389730 O hO).asIdeal ↔ O.valuation (X.germToFunctionField U b) < 1 :=
  O.valuation_lt_one_iff ⟨_, hO b⟩

private theorem w295160 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (hy : hU.fromSpec (w389730 O hO) ∈ U) :
    w685947 O
      (algebraMap (X.presheaf.stalk (hU.fromSpec (w389730 O hO))) X.functionField) := by
  set p := w389730 O hO
  set x : U := ⟨hU.fromSpec p, hy⟩
  change w685947 O (algebraMap (X.presheaf.stalk (x : X)) X.functionField)
  let : Algebra Γ(X, U) (X.presheaf.stalk (x : X)) := (X.presheaf.germ U x x.2).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p.asIdeal :=
    hU.isLocalization_stalk' p hy
  have w428092 : ∀ b : Γ(X, U), algebraMap (X.presheaf.stalk (x : X)) X.functionField
      (algebraMap Γ(X, U) _ b) = X.germToFunctionField U b :=
    fun b => Scheme.algebraMap_germ_eq_germToFunctionField X hy b
  have w107972 : ∀ (r : Γ(X, U)) (s : p.asIdeal.primeCompl),
      O.valuation (algebraMap (X.presheaf.stalk (x : X)) X.functionField
        (IsLocalization.mk' _ r s)) = O.valuation (X.germToFunctionField U r) := by
    intro r s
    have hs : O.valuation (X.germToFunctionField U s) = 1 := by
      rcases O.valuation_lt_one_or_eq_one ⟨_, hO s⟩ with h | h
      · exact absurd ((w723444 O hO s).mpr h) s.2
      · exact h
    have hspec := congrArg (fun a => O.valuation
      (algebraMap (X.presheaf.stalk (x : X)) X.functionField a))
      (IsLocalization.mk'_spec (X.presheaf.stalk (x : X)) r s)
    simp only [map_mul, w428092] at hspec
    rw [hs, mul_one] at hspec
    exact hspec
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [← O.valuation_le_one_iff, w107972]
    exact O.valuation_le_one ⟨_, hO r⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [w107972]
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (S := X.presheaf.stalk (x : X))
      (I := p.asIdeal)] at ha
    exact (w723444 O hO r).mp ha

end w439130.v875870.w825710

namespace w439130.v875870

theorem w565500 : w825710 := by
  intro k _ V U O ⟨x₀, hx₀⟩ hO
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have w494166 : ∀ b : Γ(V.X, U.1), V.X.germToFunctionField U.1 b ∈ O := fun b =>
    hO _ fun x hx => w825710.w756488 b hx
  have hU : IsAffineOpen U.1 := U.2
  have hy : hU.fromSpec (w825710.w389730 O w494166) ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  exact ⟨_, hy, w825710.w295160 hU O w494166 hy⟩

end w439130.v875870
