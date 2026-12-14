import P.M81649

set_option autoImplicit false

noncomputable section
namespace w581521.v974137.T
open MvPowerSeries

variable {σ : Type} [Finite σ]

theorem w166505 {R : Type} [CommRing R] {f : MvPowerSeries σ R} (h : constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) := by
  classical
  haveI := Fintype.ofFinite σ
  choose k hk using fun (m : σ →₀ ℕ) (h : m ≠ 0) => Finsupp.ne_iff.mp h
  let g : σ → MvPowerSeries σ R := fun i m => if h : m = 0 then 0 else if k m h = i then coeff m f else 0
  have hg : ∀ i m, coeff m (g i) = if h : m = 0 then 0 else if k m h = i then coeff m f else 0 := fun _ _ => rfl
  rw [show f = ∑ i, g i from MvPowerSeries.ext fun m => by
    by_cases h0 : m = 0 <;> simp [hg, h0, h]]
  refine Ideal.sum_mem _ fun i _ => Ideal.mem_of_dvd _ (X_dvd_iff.mpr fun m hm => ?_) (Ideal.subset_span ⟨i, rfl⟩)
  rw [hg]
  split_ifs with h1 h2
  exacts [rfl, absurd hm (h2 ▸ hk m h1), rfl]

theorem w968415 {R : Type} [CommRing R] {f : MvPowerSeries σ R}
    (h : f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) : constantCoeff f = 0 :=
  (Ideal.span_le (I := RingHom.ker constantCoeff)).mpr (by rintro _ ⟨i, rfl⟩; exact constantCoeff_X i) h

theorem w141235 {A S T : Type} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra.FormallySmooth A S]
    (I : Ideal T) [IsAdicComplete I T] (α : A →+* T) (c : S →+* T) (h : ∀ a, c (algebraMap A S a) - α a ∈ I) :
    ∃ g : S →+* T, g.comp (algebraMap A S) = α ∧ ∀ s, g s - c s ∈ I := by
  letI := α.toAlgebra
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := A) (I := I)
    ⟨(Ideal.Quotient.mk I).comp c, fun a => Ideal.Quotient.eq.mpr (h a)⟩
  exact ⟨g, RingHom.ext g.commutes, fun s => Ideal.Quotient.eq.mp (AlgHom.congr_fun hg s)⟩

theorem w296273 {A S T : Type} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra.FormallyUnramified A S]
    (I : Ideal T) [IsHausdorff I T] (g g' : S →+* T) (h : g'.comp (algebraMap A S) = g.comp (algebraMap A S))
    (h' : ∀ s, g s - g' s ∈ I) : g = g' := by
  letI := (g.comp (algebraMap A S)).toAlgebra
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := A) I
    (by simpa using (inferInstance : IsHausdorff I T).iInf_pow_smul) (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', RingHom.congr_fun h⟩) fun s => Ideal.Quotient.eq.mpr (h' s))

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries σ A) (hτ : ∀ a, constantCoeff (τ a) = a)
include hτ

theorem w026323 (S : Type) [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S] : ∃ g : S →+* MvPowerSeries σ S,
    g.comp (algebraMap A S) = (map (algebraMap A S)).comp τ ∧ ∀ s, constantCoeff (g s) = s := by
  obtain ⟨g, h1, h2⟩ := w141235 (Ideal.span (Set.range X)) ((map (algebraMap A S)).comp τ) (C : S →+* MvPowerSeries σ S)
    fun a => w166505 (by simp [hτ])
  exact ⟨g, h1, fun s => by simpa [sub_eq_zero] using w968415 (h2 s)⟩

theorem w769232 (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra A B]
    [Algebra.FormallySmooth A (FractionRing B)] (h : ∀ (P : Ideal B) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) → Algebra.FormallyEtale A (Localization.AtPrime P)) :
    ∃ g : B →+* MvPowerSeries σ B, g.comp (algebraMap A B) = (map (algebraMap A B)).comp τ ∧
      ∀ b, constantCoeff (g b) = b := by
  obtain ⟨G, w979360, G2⟩ := w026323 τ hτ (FractionRing B)
  have inj := IsFractionRing.injective B (FractionRing B)
  have inj' : Function.Injective (map (σ := σ) (algebraMap B (FractionRing B))) := fun f f' e =>
    MvPowerSeries.ext fun m => inj (by simpa using congrArg (coeff m) e)
  have key : ∀ b m, ∃ c, algebraMap B (FractionRing B) c = coeff m (G (algebraMap B _ b)) := fun b m =>
    Submodule.mem_one.mp (w038255 _ fun P _ hP => by
      haveI := h P hP
      obtain ⟨g, g1, g2⟩ := w026323 τ hτ (Localization.AtPrime P)
      obtain ⟨ι, hι⟩ : ∃ ι : Localization.AtPrime P →+* FractionRing B, ∀ b, ι (algebraMap B _ b) = algebraMap B _ b :=
        ⟨IsLocalization.lift (M := P.primeCompl) fun y => IsUnit.mk0 _
          ((map_ne_zero_iff _ inj).mpr fun e => y.2 (e ▸ P.zero_mem)), IsLocalization.lift_eq _⟩
      have hA : ι.comp (algebraMap A _) = algebraMap A (FractionRing B) := RingHom.ext fun a => by
        rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A B, hι, ← IsScalarTower.algebraMap_apply]
      have e := w296273 (A := A) (Ideal.span (Set.range X)) (G.comp ι) ((map ι).comp g)
        (by rw [RingHom.comp_assoc, RingHom.comp_assoc, g1, hA, w979360, ← RingHom.comp_assoc, ← map_comp, hA])
        fun s => w166505 (by simp [G2, g2])
      obtain ⟨⟨c, t⟩, hc⟩ := IsLocalization.surj P.primeCompl (coeff m (g (algebraMap B _ b)))
      refine ⟨t, t.2, Submodule.mem_one.mpr ⟨c, ?_⟩⟩
      rw [← hι b, ← RingHom.comp_apply, e, RingHom.comp_apply, coeff_map, ← hι c, ← hc, map_mul, hι, Algebra.smul_def,
        mul_comm])
  choose g hg using key
  have hg' : ∀ b, map (algebraMap B (FractionRing B)) (show MvPowerSeries σ B from g b) = G (algebraMap B _ b) :=
    fun b => MvPowerSeries.ext fun m => hg b m
  refine ⟨⟨⟨⟨fun b => g b, inj' ?_⟩, fun _ _ => inj' ?_⟩, inj' ?_, fun _ _ => inj' ?_⟩, RingHom.ext fun a => inj' ?_,
    fun b => inj ((hg b 0).trans (G2 _))⟩
  · exact (hg' _).trans (by simp only [map_one])
  · exact (hg' _).trans (by rw [map_mul, map_mul, map_mul, ← hg', ← hg'])
  · exact (hg' _).trans (by simp only [map_zero])
  · exact (hg' _).trans (by rw [map_add, map_add, map_add, ← hg', ← hg'])
  · refine (hg' _).trans ?_
    rw [← IsScalarTower.algebraMap_apply, ← RingHom.comp_apply, w979360, IsScalarTower.algebraMap_eq A B, map_comp]; rfl

theorem w620129 (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra A B]
    [Algebra.FormallySmooth A (FractionRing B)] (h : ∀ (P : Ideal B) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) → Algebra.FormallyEtale A (Localization.AtPrime P))
    {O : Type} [CommRing O] (x : B →+* O) : ∃ s : B →+* MvPowerSeries σ O,
      s.comp (algebraMap A B) = (map (x.comp (algebraMap A B))).comp τ ∧ ∀ b, constantCoeff (s b) = x b := by
  obtain ⟨g, g1, g2⟩ := w769232 τ hτ B h
  exact ⟨(map x).comp g, by rw [RingHom.comp_assoc, g1, map_comp, RingHom.comp_assoc], fun b => by simp [g2]⟩

end w581521.v974137.T
