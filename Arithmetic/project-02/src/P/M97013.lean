import P.M88830
noncomputable section
namespace w439130.w893729.w052580.w429407
open KaehlerDifferential w285463

lemma w920839 (R B : Type) [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}
    (P : Algebra.Presentation R B (Fin (n + 1)) (Fin n)) : Algebra.FiniteType R B :=
  Algebra.FiniteType.of_surjective (MvPolynomial.aeval P.val)
    (fun x => ⟨P.σ x, P.aeval_val_σ x⟩)

variable (A R w765278 B S K E : Type) [CommRing A] [IsDomain A] [CommRing R] [CommRing w765278] [CommRing B] [CommRing S]
  [IsLocalRing S] [IsDomain S] [Field K] [Field E]
  [Algebra A E] [Algebra E K] [Algebra A K] [IsScalarTower A E K] [IsFractionRing A E]
  [Algebra A w765278] [Algebra w765278 K] [IsScalarTower A w765278 K] [Algebra.FormallyUnramified A w765278]
  [Algebra R w765278] [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
  [Algebra w765278 S] [IsScalarTower R w765278 S] [Algebra S K] [IsScalarTower w765278 S K] [IsFractionRing S K]

include A E in
theorem v537254 (M : Submonoid R) [IsLocalization M w765278] (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime S q]
    (hE : Module.finrank K Ω[K⁄E] = 1) (rank : v861911.v589840) (sub : v861911.v603435)
    (d : Derivation R B B) (hd : w251316 d) :
    Algebra.FormallySmooth w765278 S ↔ ∃ b, d b ∉ q := by
  have : Algebra.FormallyEtale R w765278 := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallyEtale B S := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  obtain ⟨n, P, hP⟩ := hd
  have : Algebra.FiniteType R B := w920839 R B P
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S q.primeCompl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R B S
  constructor
  · intro hs
    by_contra hno
    push Not at hno
    let w316332 := LinearEquiv.ofBijective _ (w506083 R w765278 S)
    have : Module.Finite S Ω[S⁄w765278] := Module.Finite.equiv w316332
    have hK : Module.finrank K Ω[K⁄w765278] = 1 := by
      rw [← (LinearEquiv.ofBijective _ (w506083 A w765278 K)).finrank_eq]
      exact w978710 A E K hE
    obtain ⟨ω, hω⟩ := w403561 w765278 S K hK
    obtain ⟨ω', w399353⟩ := w316332.surjective ω
    have hcyc : ∀ x : Ω[S⁄R], ∃ c : S, x = c • ω' := by
      intro x
      obtain ⟨c, hc⟩ := hω (w316332 x)
      exact ⟨c, w316332.injective (by rw [map_smul, w399353, hc])⟩
    let _ : Algebra B (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap B S)).toAlgebra
    let _ : Algebra R (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower B S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R B (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun x => by
      change (algebraMap S _) (algebraMap R S x) = (algebraMap S _) (algebraMap B S (algebraMap R B x))
      rw [IsScalarTower.algebraMap_apply R B S x])
    obtain ⟨d₁, d₂, u, f, w713276⟩ := rank R B d ⟨n, P, hP⟩ (IsLocalRing.ResidueField S) (fun b => by
      change IsLocalRing.residue S (algebraMap B S (d b)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
      exact hno b)
    obtain ⟨D₁, w731726⟩ := v973109 R B S _ d₁
    obtain ⟨D₂, w027689⟩ := v973109 R B S _ d₂
    apply w713276
    have := v232785 R S _ ω' hcyc D₁ D₂ (algebraMap B S u) (algebraMap B S f)
    rwa [w731726, w731726, w027689, w027689] at this
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, w387345⟩ := sub R B d ⟨n, P, hP⟩ q inferInstance ⟨b, hb⟩
    have := w387345.isStandardSmooth
    have hu : IsUnit (algebraMap B S r) := IsLocalization.map_units S (⟨r, hr⟩ : q.primeCompl)
    let _ : Algebra (Localization.Away r) S := (IsLocalization.Away.lift r hu).toAlgebra
    have : IsScalarTower B (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      change algebraMap B S x = IsLocalization.lift _ (algebraMap B _ x)
      rw [IsLocalization.lift_eq])
    have : IsScalarTower R (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply R B (Localization.Away r) x,
        ← IsScalarTower.algebraMap_apply B (Localization.Away r) S, ← IsScalarTower.algebraMap_apply R B S])
    have : Algebra.FormallyEtale B (Localization.Away r) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
    have : Algebra.FormallyEtale (Localization.Away r) S := Algebra.FormallyEtale.of_restrictScalars (R := B)
    have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R (Localization.Away r) S
    exact Algebra.FormallySmooth.localization_base M

end w439130.w893729.w052580.w429407
