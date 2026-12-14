import Mathlib
import R.M62918

universe u

namespace w947660

@[reducible] def w543347 (k : Type u) [Field k] (m : ℕ) : Type u :=
  MvPolynomial (ULift.{u} (Fin m)) k

noncomputable def w721974 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (w543347 k m) S] (j : Fin m) : S :=
  algebraMap (w543347 k m) S (MvPolynomial.X (ULift.up.{u} j))

theorem w588875 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (w543347 k m) S] (j : Fin m) :
    w721974 k m S j =
      algebraMap (w543347 k m) S (MvPolynomial.X (ULift.up.{u} j)) :=
  rfl

private theorem w142300 (k : Type u) [Field k] (m : ℕ)
    (p : Ideal (w543347 k m)) (hp : p.IsPrime) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have := hp
  infer_instance

private theorem w860241 (P S : Type u) [CommRing P] [CommRing S] [Algebra P S]
    [Algebra.Etale P S] [IsNoetherianRing P]
    (hreg : ∀ (p : Ideal P) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] :
    IsRegularLocalRing A ∧
      ringKrullDim A = ringKrullDim (Localization.AtPrime (q.comap (algebraMap P S))) := by
  have : Algebra.FiniteType P S := inferInstance
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing P S
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.primeCompl A inferInstance
  have : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A q
  let : Algebra P A := ((algebraMap S A).comp (algebraMap P S)).toAlgebra
  have : IsScalarTower P S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Flat P S := inferInstance
  have : Module.Flat S A := IsLocalization.flat A q.primeCompl
  have : Module.Flat P A := Module.Flat.trans P S A
  have : Algebra.FormallyUnramified P S := inferInstance
  have : Algebra.FormallyUnramified S A :=
    Algebra.FormallyUnramified.of_isLocalization q.primeCompl
  have : Algebra.FormallyUnramified P A := Algebra.FormallyUnramified.comp P S A
  have : Algebra.EssFiniteType P S := inferInstance
  have : Algebra.EssFiniteType S A := Algebra.EssFiniteType.of_isLocalization A q.primeCompl
  have : Algebra.EssFiniteType P A := Algebra.EssFiniteType.comp P S A
  have w459090 : ∀ y : (q.comap (algebraMap P S)).primeCompl, IsUnit (algebraMap P A (y : P)) := by
    rintro ⟨y, hy⟩
    have hy' : algebraMap P S y ∈ q.primeCompl := hy
    have h := IsLocalization.map_units A ⟨algebraMap P S y, hy'⟩
    rw [IsScalarTower.algebraMap_apply P S A]
    exact h
  let : Algebra (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    (IsLocalization.lift w459090).toAlgebra
  have : IsScalarTower P (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq w459090 x).symm
  have : Module.Flat (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime (q.comap (algebraMap P S)))
      (q.comap (algebraMap P S)).primeCompl A).mpr ‹_›
  have : Algebra.FormallyUnramified (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    Algebra.FormallyUnramified.localization_base (M := (q.comap (algebraMap P S)).primeCompl)
  have : Algebra.EssFiniteType (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    Algebra.EssFiniteType.of_comp P (Localization.AtPrime (q.comap (algebraMap P S))) A
  have : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap P S))) :=
    hreg _
  have : IsLocalHom (algebraMap (Localization.AtPrime (q.comap (algebraMap P S))) A) := by
    constructor
    intro r hr
    obtain ⟨⟨x, s⟩, hx⟩ :=
      IsLocalization.surj (M := (q.comap (algebraMap P S)).primeCompl) r
    have hxA : algebraMap (Localization.AtPrime (q.comap (algebraMap P S))) A r
        * algebraMap P A (s : P) = algebraMap P A x := by
      have h := congrArg (algebraMap (Localization.AtPrime (q.comap (algebraMap P S))) A) hx
      rw [map_mul] at h
      rw [IsScalarTower.algebraMap_apply P
            (Localization.AtPrime (q.comap (algebraMap P S))) A (s : P),
        IsScalarTower.algebraMap_apply P
            (Localization.AtPrime (q.comap (algebraMap P S))) A x]
      exact h
    have h2 : IsUnit (algebraMap P A x) := by
      rw [← hxA]
      exact hr.mul (w459090 s)
    have h3 : IsUnit (algebraMap S A (algebraMap P S x)) := by
      rw [← IsScalarTower.algebraMap_apply P S A]
      exact h2
    have h4 : algebraMap P S x ∈ q.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff A q (algebraMap P S x)).mp h3
    have h5 : x ∈ (q.comap (algebraMap P S)).primeCompl := h4
    have w911673 : IsUnit (algebraMap P (Localization.AtPrime (q.comap (algebraMap P S))) x) :=
      IsLocalization.map_units _ ⟨x, h5⟩
    rw [← hx] at w911673
    exact (IsUnit.mul_iff.mp w911673).1
  exact ⟨w048072
      (Localization.AtPrime (q.comap (algebraMap P S))) A,
    w685818
      (Localization.AtPrime (q.comap (algebraMap P S))) A⟩

theorem w550799 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] :
    IsRegularLocalRing A :=
  (w860241 (w543347 k m) S
    (by intro p hp; exact w142300 k m p hp) q A).1

theorem w358300 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    (q : Ideal S) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) :=
  w550799 k m S q (Localization.AtPrime q)

theorem w825645 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] :
    ringKrullDim A =
      ringKrullDim
        (Localization.AtPrime (q.comap (algebraMap (w543347 k m) S))) :=
  (w860241 (w543347 k m) S
    (by intro p hp; exact w142300 k m p hp) q A).2

theorem w256724 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    (q : Ideal S) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime q) =
      ringKrullDim
        (Localization.AtPrime (q.comap (algebraMap (w543347 k m) S))) :=
  w825645 k m S q (Localization.AtPrime q)

theorem w826421 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S]
    [Algebra.Etale (w543347 k m) S] (p : Ideal (w543347 k m))
    [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    IsRegularLocalRing (Localization.AtPrime q) :=
  w358300 k m S q

theorem w413870 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S]
    [Algebra.Etale (w543347 k m) S] (p : Ideal (w543347 k m))
    [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime p) := by
  have h : p = q.comap (algebraMap (w543347 k m) S) := ‹q.LiesOver p›.over
  subst h
  exact w256724 k m S q

end w947660
