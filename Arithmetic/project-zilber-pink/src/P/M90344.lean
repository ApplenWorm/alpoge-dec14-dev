module
public import P.M70363
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

@[expose] public section

namespace w729997

variable {A R B ι Φ : Type*} [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B]
  [Algebra R B] [IsScalarTower A R B]

private theorem w289212 (t : R) [IsLocalization.Away t B]
    (W : Φ → R) (ht : t ∈ (Ideal.span (Set.range W)).radical) :
    Ideal.span (Set.range fun l ↦ algebraMap R B (W l)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  apply Ideal.eq_top_of_isUnit_mem _ _ ((IsLocalization.Away.algebraMap_isUnit (S := B) t).pow n)
  rw [← map_pow, Set.range_comp' (algebraMap R B) W, ← Ideal.map_span]
  exact Ideal.mem_map_of_mem _ hn

private theorem w660890 (t : R) [IsLocalization.Away t B] (W : Φ → R)
    (f : Φ → ι → R)
    (h : ∀ l, (MvPolynomial.aeval (fun i ↦ algebraMap R (Localization.Away (W l)) (f l i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (W l)).toRingHom.Etale) (l : Φ) :
    ∃ b : Module.Basis ι (Localization.Away (algebraMap R B (W l)))
        Ω[Localization.Away (algebraMap R B (W l))⁄A],
      ∀ i, b i = KaehlerDifferential.D A _ (algebraMap R _ (f l i)) := by
  set w865836 := Localization.Away (algebraMap R B (W l))
  have : IsLocalization.Away (t * W l) w865836 := IsLocalization.Away.mul' B w865836 t (W l)
  have : IsScalarTower A R w865836 := IsScalarTower.of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq A B w865836, IsScalarTower.algebraMap_eq R B w865836,
      IsScalarTower.algebraMap_eq A R B, RingHom.comp_assoc]
  have hL := w804999 (A := A) (f l) (fun _ : Unit ↦ W l) (t * W l)
    (Ideal.le_radical (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ ↦ h l
  let e : Localization.Away (t * W l) ≃ₐ[A] w865836 :=
    (IsLocalization.algEquiv (Submonoid.powers (t * W l)) _ w865836).restrictScalars A
  have key : (MvPolynomial.aeval (fun i ↦ algebraMap R w865836 (f l i)) : MvPolynomial ι A →ₐ[A] w865836) =
      e.toAlgHom.comp (MvPolynomial.aeval fun i ↦ algebraMap R (Localization.Away (t * W l))
        (f l i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [e]
  refine w255107 (B := A) _ ?_
  let : Algebra (MvPolynomial ι A) (Localization.Away (t * W l)) :=
    (MvPolynomial.aeval fun i ↦ algebraMap R (Localization.Away (t * W l)) (f l i) :
      MvPolynomial ι A →ₐ[A] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial ι A) (Localization.Away (t * W l)) := hL
  let : Algebra (MvPolynomial ι A) w865836 :=
    (MvPolynomial.aeval fun i ↦ algebraMap R w865836 (f l i) :
      MvPolynomial ι A →ₐ[A] w865836).toRingHom.toAlgebra
  let e' : Localization.Away (t * W l) ≃ₐ[MvPolynomial ι A] w865836 :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun P ↦ by
      simp [RingHom.algebraMap_toAlgebra, key]
  exact Algebra.Etale.of_equiv e'

theorem w460115 (t : R) [IsLocalization.Away t B] (W : Φ → R)
    (ht : t ∈ (Ideal.span (Set.range W)).radical) (f : Φ → ι → R)
    (h : ∀ l, (MvPolynomial.aeval (fun i ↦ algebraMap R (Localization.Away (W l)) (f l i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (W l)).toRingHom.Etale) :
    Submodule.span B (Set.range fun p : Φ × ι ↦
      KaehlerDifferential.D A B (algebraMap R B (f p.1 p.2))) = ⊤ := by
  set N := Submodule.span B (Set.range fun p : Φ × ι ↦
    KaehlerDifferential.D A B (algebraMap R B (f p.1 p.2)))
  rw [eq_top_iff]
  rintro ω -
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem N _
    (w289212 (B := B) t W ht) ω ?_
  intro r
  obtain ⟨l, hl⟩ := r.2
  rw [← hl]
  set w := algebraMap R B (W l)
  set w865836 := Localization.Away w
  let g := KaehlerDifferential.map A A B w865836
  obtain ⟨b, hb⟩ := w660890 (B := B) t W f h l
  have hsub : Set.range b ⊆ g '' Set.range fun p : Φ × ι ↦
      KaehlerDifferential.D A B (algebraMap R B (f p.1 p.2)) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨_, ⟨(l, i), rfl⟩, ?_⟩
    simp only [g, KaehlerDifferential.map_D, hb]
    rw [← IsScalarTower.algebraMap_apply]
  have hmem : g ω ∈ N.localized' w865836 (Submonoid.powers w) g := by
    have htop : Submodule.span w865836 (g '' Set.range fun p : Φ × ι ↦
        KaehlerDifferential.D A B (algebraMap R B (f p.1 p.2))) = ⊤ := by
      rw [eq_top_iff, ← b.span_eq]
      exact Submodule.span_mono hsub
    rw [Submodule.localized'_span, htop]
    trivial
  obtain ⟨m, hm, s, hms⟩ := (Submodule.mem_localized' _ _ _ _ _).mp hmem
  rw [IsLocalizedModule.mk'_eq_iff] at hms
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers w) (f := g)
    (x₁ := s • ω) (x₂ := m) (by rw [Submonoid.smul_def, map_smul, hms, Submonoid.smul_def])
  obtain ⟨k, hk⟩ := (c * s).2
  dsimp only at hk
  refine ⟨k, ?_⟩
  change w ^ k • ω ∈ N
  rw [hk, Submonoid.coe_mul, mul_smul, ← Submonoid.smul_def, ← Submonoid.smul_def, hc]
  exact N.smul_of_tower_mem c hm

theorem w762938 [Fintype ι] (t : R) [IsLocalization.Away t B]
    (W : Φ → R) (ht : t ∈ (Ideal.span (Set.range W)).radical) (f : Φ → ι → R)
    (h : ∀ l, (MvPolynomial.aeval (fun i ↦ algebraMap R (Localization.Away (W l)) (f l i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (W l)).toRingHom.Etale) (q : PrimeSpectrum B) :
    Module.rankAtStalk (R := B) Ω[B⁄A] q = Fintype.card ι := by
  obtain ⟨l, hl⟩ : ∃ l, algebraMap R B (W l) ∉ q.asIdeal := by
    by_contra! H
    refine q.isPrime.ne_top (top_le_iff.mp ?_)
    rw [← w289212 (B := B) t W ht, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact H l
  have hs := w289212 (B := B) t W ht
  have hbasis (r : Set.range fun l ↦ algebraMap R B (W l)) :
      Nonempty (Module.Basis ι (Localization.Away r.1) Ω[Localization.Away r.1⁄A]) := by
    obtain ⟨_, l, rfl⟩ := r
    obtain ⟨b, -⟩ := w660890 (B := B) t W f h l
    exact ⟨b⟩
  have : Module.Finite B Ω[B⁄A] :=
    Module.Finite.of_localizationSpan' _ hs (Rₚ := fun r ↦ Localization.Away r.1)
      (fun r ↦ KaehlerDifferential.map A A B (Localization.Away r.1))
      fun r ↦ .of_basis (hbasis r).some
  have : Module.Flat B Ω[B⁄A] :=
    Module.flat_of_isLocalized_span (R := B) (S := B) (M := Ω[B⁄A]) _ hs
      (fun r ↦ Ω[Localization.Away r.1⁄A])
      (fun r ↦ KaehlerDifferential.map A A B (Localization.Away r.1)) fun r ↦ by
        have : Module.Free (Localization.Away r.1) Ω[Localization.Away r.1⁄A] :=
          .of_basis (hbasis r).some
        have := IsLocalization.flat (Localization.Away r.1) (Submonoid.powers r.1)
        exact Module.Flat.trans B (Localization.Away r.1) _
  set w := algebraMap R B (W l)
  set w865836 := Localization.Away w
  obtain ⟨p, hp⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B w865836)) := by
    rw [PrimeSpectrum.localization_away_comap_range w865836 w]
    exact hl
  obtain ⟨b, -⟩ := w660890 (B := B) t W f h l
  have : Nontrivial w865836 :=
    ⟨⟨0, 1, fun h0 ↦
      p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h0 ▸ p.asIdeal.zero_mem))⟩⟩
  have : Module.Free w865836 Ω[w865836⁄A] := .of_basis b
  have : Module.Finite w865836 Ω[w865836⁄A] := .of_basis b
  have hbc : IsBaseChange w865836 (KaehlerDifferential.map A A B w865836) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers w) w865836 _).mp inferInstance
  rw [← hp, ← Module.rankAtStalk_isBaseChange hbc p, Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_eq_card_basis b]
  rfl

end w729997
