module

public import Mathlib

@[expose] public section

namespace w439130.V.w052580

private theorem w354357 (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hle : p ≤ Ideal.under R Q) :
    ∃ P : Ideal S, P ≤ Q ∧ P.IsPrime ∧ Ideal.under R P = p := by
  rcases eq_or_lt_of_le hle with h | h
  · exact ⟨Q, le_rfl, ‹Q.IsPrime›, h.symm⟩
  · obtain ⟨P, hPQ, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := R) Q h
    exact ⟨P, hPQ, hP, hlo.over.symm⟩

private theorem w677292 (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (n : ℕ) :
    ∀ (p : LTSeries (PrimeSpectrum R)), p.length = n →
      ∀ (Q : Ideal S), Q.IsPrime → p.last.asIdeal ≤ Ideal.under R Q →
        ∃ q : LTSeries (PrimeSpectrum S), q.length = n ∧ q.last.asIdeal ≤ Q ∧
          Ideal.under R q.last.asIdeal = p.last.asIdeal := by
  induction n with
  | zero =>
      intro p hp Q hQ hle
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, w563765⟩ := w354357 R S p.last.asIdeal Q hle
      exact ⟨RelSeries.singleton _ ⟨P, hP⟩, rfl, hPQ, w563765⟩
  | succ n ih =>
      intro p hp Q hQ hle
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, w563765⟩ := w354357 R S p.last.asIdeal Q hle
      have hlen : p.length ≠ 0 := by omega
      have hlt : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hlen
      have w714851 : p.eraseLast.last.asIdeal < p.last.asIdeal :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt
      have hlen' : p.eraseLast.length = n := by
        have := RelSeries.eraseLast_length p
        omega
      have hle' : p.eraseLast.last.asIdeal ≤ Ideal.under R P := by
        rw [w563765]
        exact le_of_lt w714851
      obtain ⟨q, w094685, w423175, hq3⟩ := ih p.eraseLast hlen' P hP hle'
      have w713276 : q.last.asIdeal ≠ P := by
        intro h
        rw [h, w563765] at hq3
        exact (ne_of_lt w714851) hq3.symm
      have hrel : q.last < (⟨P, hP⟩ : PrimeSpectrum S) :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne w423175 w713276)
      refine ⟨q.snoc ⟨P, hP⟩ hrel, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, w094685]
      · rw [RelSeries.last_snoc]; exact hPQ
      · rw [RelSeries.last_snoc]; exact w563765

private theorem w081796 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.HasGoingDown R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  have key : ∀ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞) ≤ ringKrullDim S := by
    intro p
    have hmax : p.last.asIdeal ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal p.last.isPrime.ne_top
    have hp : p.last.asIdeal ≤ Ideal.under R (IsLocalRing.maximalIdeal S) := by
      intro x hx
      exact map_nonunit (algebraMap R S) x (hmax hx)
    obtain ⟨q, w094685, -, -⟩ :=
      w677292 R S p.length p rfl (IsLocalRing.maximalIdeal S)
        inferInstance hp
    calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := by rw [w094685]
      _ ≤ ringKrullDim S := Order.LTSeries.length_le_krullDim q
  exact iSup_le key

private theorem w048072 (R S : Type*) [CommRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    IsRegularLocalRing S := by
  have : Algebra.HasGoingDown R S := inferInstance
  have h1 : ringKrullDim R ≤ ringKrullDim S := w081796 R S
  have hR : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    (isRegularLocalRing_iff R).mp inferInstance
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  have h4 : (IsLocalRing.maximalIdeal S).spanFinrank
      ≤ (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  have hh : (IsLocalRing.maximalIdeal S).height
      ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have w399561 : ringKrullDim S ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
    exact_mod_cast hh
  refine (isRegularLocalRing_iff S).mpr (le_antisymm ?_ w399561)
  calc ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞)
      ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) := by exact_mod_cast h4
    _ = ringKrullDim R := hR
    _ ≤ ringKrullDim S := h1

theorem w286466 (P S : Type*) [CommRing P] [CommRing S]
    [Algebra P S] [Algebra.Etale P S] [IsRegularRing P] (q : Ideal S) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  set A := Localization.AtPrime q
  have : Algebra.FiniteType P S := inferInstance
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing P S
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.primeCompl A inferInstance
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
  set p := q.comap (algebraMap P S)
  have w459090 : ∀ y : p.primeCompl, IsUnit (algebraMap P A (y : P)) := by
    rintro ⟨y, hy⟩
    have hy' : algebraMap P S y ∈ q.primeCompl := hy
    have h := IsLocalization.map_units A ⟨algebraMap P S y, hy'⟩
    rw [IsScalarTower.algebraMap_apply P S A]
    exact h
  let : Algebra (Localization.AtPrime p) A := (IsLocalization.lift w459090).toAlgebra
  have : IsScalarTower P (Localization.AtPrime p) A :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq w459090 x).symm
  have : Module.Flat (Localization.AtPrime p) A :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl A).mpr ‹_›
  have : Algebra.FormallyUnramified (Localization.AtPrime p) A :=
    Algebra.FormallyUnramified.localization_base (M := p.primeCompl)
  have : Algebra.EssFiniteType (Localization.AtPrime p) A :=
    Algebra.EssFiniteType.of_comp P (Localization.AtPrime p) A
  have : IsLocalHom (algebraMap (Localization.AtPrime p) A) := by
    constructor
    intro r hr
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (M := p.primeCompl) r
    have hxA : algebraMap (Localization.AtPrime p) A r * algebraMap P A (s : P) =
        algebraMap P A x := by
      have h := congrArg (algebraMap (Localization.AtPrime p) A) hx
      rw [map_mul] at h
      rw [IsScalarTower.algebraMap_apply P (Localization.AtPrime p) A (s : P),
        IsScalarTower.algebraMap_apply P (Localization.AtPrime p) A x]
      exact h
    have h2 : IsUnit (algebraMap P A x) := by
      rw [← hxA]
      exact hr.mul (w459090 s)
    have h3 : IsUnit (algebraMap S A (algebraMap P S x)) := by
      rw [← IsScalarTower.algebraMap_apply P S A]
      exact h2
    have h4 : algebraMap P S x ∈ q.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff A q (algebraMap P S x)).mp h3
    have w911673 : IsUnit (algebraMap P (Localization.AtPrime p) x) :=
      IsLocalization.map_units _ (⟨x, h4⟩ : p.primeCompl)
    rw [← hx] at w911673
    exact (IsUnit.mul_iff.mp w911673).1
  exact w048072 (Localization.AtPrime p) A

end w439130.V.w052580
