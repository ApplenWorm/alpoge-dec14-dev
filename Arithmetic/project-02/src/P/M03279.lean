import P.M58238

noncomputable section

namespace w439130.w285463.v861911



theorem w520304 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (S' : Subalgebra R S) (r : S')
    (H : Function.Surjective (Localization.awayMap S'.val.toRingHom r)) (s : S) :
    ∃ s' ∈ S', ∃ n k : ℕ, (r : S) ^ k * (s * (r : S) ^ n) = (r : S) ^ k * s' := by
  obtain ⟨y, hy⟩ := H (algebraMap S (Localization.Away (r : S)) s)
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) y
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hb
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk'] at hy
  generalize_proofs hp at hy
  have hy2 := (IsLocalization.mk'_eq_iff_eq_mul).1 hy
  change algebraMap S (Localization.Away (r : S)) (a : S) =
    algebraMap S (Localization.Away (r : S)) s * algebraMap S _ ((r : S) ^ n) at hy2
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers (r : S))] at hy2
  obtain ⟨⟨c, hc⟩, hk⟩ := hy2
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hc
  exact ⟨a, a.2, n, k, by simpa using hk.symm⟩

theorem w450640 {R S M L : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Field M] [Field L] [Algebra M L] (S' : Subalgebra R S) (G : Finset S)
    (hG : ∀ x ∈ S', x ∈ Submodule.span R (G : Set S)) (r : S) (hr : r ∈ S')
    (hloc : ∀ s : S, ∃ s' ∈ S', ∃ n k : ℕ, r ^ k * (s * r ^ n) = r ^ k * s')
    (t : R →+* M) (ρ : S →+* L) (hρ : v129616 t ρ) (hρr : ρ r ≠ 0) :
    FiniteDimensional M L ∧ Module.finrank M L ≤ G.card := by
  classical
  set V : Submodule M L := Submodule.span M ((G.image ρ : Finset L) : Set L) with hV
  have w359748 : FiniteDimensional M V := FiniteDimensional.span_finset M _
  have w477261 : ∀ x ∈ Submodule.span R (G : Set S), ρ x ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem ρ hy))
    | zero => simp
    | add y z _ _ hy hz => simpa using V.add_mem hy hz
    | smul a y _ hy =>
      have h1 := RingHom.congr_fun hρ.1 a
      simp only [RingHom.comp_apply] at h1
      have : ρ (a • y) = t a • ρ y := by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, h1]
      rw [this]
      exact V.smul_mem _ hy
  set B : Subalgebra M L := Algebra.adjoin M (ρ '' (S' : Set S)) with hB
  have w648258 : Subalgebra.toSubmodule B ≤ V := by
    rw [hB, Algebra.adjoin_eq_span, Submodule.span_le]
    intro y hy
    have w005232 : Submonoid.closure (ρ '' (S' : Set S)) ≤ S'.toSubmonoid.map ρ := by
      rw [Submonoid.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submonoid.mem_map.1 (w005232 hy)
    exact w477261 x (hG x hx)
  have w237880 : (Subalgebra.toSubmodule B).FG := by
    have := Submodule.finiteDimensional_of_le w648258
    exact Module.Finite.iff_fg.1 inferInstance
  have hinv : ∀ x ∈ B, x⁻¹ ∈ B := fun x hx =>
    Subalgebra.inv_mem_of_algebraic (A := B) (x := ⟨x, hx⟩)
      (IsIntegral.of_mem_of_fg B w237880 x hx).isAlgebraic
  have hsub : ∀ s : S, ρ s ∈ B := by
    intro s
    obtain ⟨s', hs', n, k, h⟩ := hloc s
    have h2 := congrArg ρ h
    simp only [map_mul, map_pow] at h2
    have h3 : ρ s * ρ r ^ n = ρ s' := mul_left_cancel₀ (pow_ne_zero _ hρr) h2
    have : ρ s = ρ s' * (ρ r ^ n)⁻¹ := by
      rw [← h3, mul_inv_cancel_right₀ (pow_ne_zero _ hρr)]
    rw [this]
    have w294697 : ρ r ∈ B := Algebra.subset_adjoin ⟨r, hr, rfl⟩
    exact B.mul_mem (Algebra.subset_adjoin ⟨s', hs', rfl⟩) (hinv _ (B.pow_mem w294697 n))
  have htop : B.toIntermediateField hinv = ⊤ := by
    rw [eq_top_iff, ← hρ.2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, rfl⟩
    exact hsub s
  have w209202 : V = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ B.toIntermediateField hinv := htop ▸ IntermediateField.mem_top
    exact w648258 hy
  refine ⟨Module.Finite.equiv (LinearEquiv.ofTop V w209202), ?_⟩
  rw [← (LinearEquiv.ofTop V w209202).finrank_eq]
  exact (finrank_span_finset_le_card (R := M) (G.image ρ)).trans Finset.card_image_le

theorem w927045 (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] [Algebra.QuasiFinite R S] :
    ∃ (F : Finset S) (N : ℕ), Ideal.span (F : Set S) = ⊤ ∧ ∀ r ∈ F,
      ∃ (S' : Subalgebra R S) (G : Finset S), G.card ≤ N ∧
        (∀ x ∈ S', x ∈ Submodule.span R (G : Set S)) ∧ r ∈ S' ∧
        ∀ s : S, ∃ s' ∈ S', ∃ n k : ℕ, r ^ k * (s * r ^ n) = r ^ k * s' := by
  classical
  let P : S → ℕ → Prop := fun r N => ∃ (S' : Subalgebra R S) (G : Finset S), G.card ≤ N ∧
    (∀ x ∈ S', x ∈ Submodule.span R (G : Set S)) ∧ r ∈ S' ∧
    ∀ s : S, ∃ s' ∈ S', ∃ n k : ℕ, r ^ k * (s * r ^ n) = r ^ k * s'
  let U : Set S := {r | ∃ N, P r N}
  have hU : Ideal.span U = ⊤ := by
    by_contra h
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ h
    have := hq.isPrime
    have : Algebra.QuasiFiniteAt R q := inferInstance
    obtain ⟨S', hfg, r, hrq, hbij⟩ :=
      (Algebra.ZariskisMainProperty.of_finiteType (R := R) q)
        |>.exists_fg_and_exists_notMem_and_awayMap_bijective
    obtain ⟨G, hG⟩ := hfg
    refine hrq (hle (Ideal.subset_span ⟨G.card, S', G, le_rfl, fun x hx => ?_, r.2,
      w520304 S' r hbij.2⟩))
    rw [hG]
    exact hx
  obtain ⟨F, w963781, hF⟩ := (Ideal.span_eq_top_iff_finite U).1 hU
  have hex : ∀ r : F, ∃ N, P r N := fun r => w963781 r.2
  choose N hN using hex
  refine ⟨F, Finset.univ.sup N, hF, fun r hr => ?_⟩
  obtain ⟨S', G, hc, h⟩ := hN ⟨r, hr⟩
  exact ⟨S', G, hc.trans (Finset.le_sup (f := N) (Finset.mem_univ _)), h⟩

theorem w029055 : w438676 := by
  intro _ R S _ _ _ hft hqf
  obtain ⟨F, N, hF, hN⟩ := w927045 R S
  refine ⟨N, fun M L _ _ _ t ρ hρ => ?_⟩
  have : ∃ r ∈ F, ρ r ≠ 0 := by
    by_contra h
    push Not at h
    have hle : Ideal.span (F : Set S) ≤ RingHom.ker ρ :=
      Ideal.span_le.2 fun r hr => (RingHom.mem_ker).2 (h r hr)
    rw [hF] at hle
    exact one_ne_zero ((RingHom.mem_ker).1 (hle Submodule.mem_top) ▸ (map_one ρ).symm)
  obtain ⟨r, w461320, hρr⟩ := this
  obtain ⟨S', G, hc, hG, hr, hloc⟩ := hN r w461320
  obtain ⟨h1, h2⟩ := w450640 S' G hG r hr hloc t ρ hρ hρr
  exact ⟨h1, h2.trans hc⟩

end w439130.w285463.v861911
