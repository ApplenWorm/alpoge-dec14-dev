import P.M35447

noncomputable section

namespace w439130.w902588.w647378.w088514

open IntermediateField Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem w033127 (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) {σ : Ω → Ω} {j j' : F ≃+* F}
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (hj' : ∀ c, j' (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j = j' := by
  have h := hA (AlgEquiv.ofRingEquiv (f := j.trans j'.symm) fun c => by
    rw [RingEquiv.trans_apply, hj, RingEquiv.symm_apply_eq, hj'])
  ext f
  have hf := DFunLike.congr_fun h f
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.one_apply] at hf
  exact (RingEquiv.symm_apply_eq _).mp hf

variable (F) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (N : v752461 L t)

def w158430 (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, v113175 F γ) (γ : Ω ≃ₐ[N.1] Ω) : F ≃+* F := (hL γ).choose

theorem w972674 (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, v113175 F γ) (γ : Ω ≃ₐ[N.1] Ω) (c : Ω) :
    w158430 F N hL γ (algebraMap Ω F c) = algebraMap Ω F (γ c) :=
  (hL γ).choose_spec c

def w006153 (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, v113175 F γ) :
    (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F) where
  toFun := w158430 F N hL
  map_one' := w033127 hA (w972674 F N hL 1) fun c => rfl
  map_mul' γ δ := w033127 hA (w972674 F N hL (γ * δ)) fun c => by
    show w158430 F N hL γ (w158430 F N hL δ _) = _
    rw [w972674, w972674]
    rfl

variable {F N}
variable (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, v113175 F γ)

theorem w311373 (γ δ : Ω ≃ₐ[N.1] Ω) (y : F) :
    w006153 F N hA hL γ (w006153 F N hA hL δ y) = w006153 F N hA hL (γ * δ) y := by
  rw [map_mul]
  rfl

theorem w468750 (γ : Ω ≃ₐ[N.1] Ω) (y : F) :
    w006153 F N hA hL γ⁻¹ (w006153 F N hA hL γ y) = y := by
  rw [w311373, inv_mul_cancel, map_one]
  rfl

theorem w586748 [w030724 Ω F] (hB : v696127 L t) (hD : w451606) (f : F) :
    ∃ N' : v752461 L t, ∀ γ : Ω ≃ₐ[N.1] Ω, (∀ a ∈ N'.1, γ a = a) → w006153 F N hA hL γ f = f := by
  obtain ⟨s, hs⟩ := hD Ω F f
  have := hB.alg
  refine ⟨⟨adjoin L⟮t⟯ (s : Set Ω), finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩, fun γ hγ => ?_⟩
  obtain ⟨j, hj, w410702⟩ := hs γ.toRingEquiv fun c hc => hγ c (subset_adjoin _ _ hc)
  have he : w006153 F N hA hL γ = j := w033127 hA (σ := γ) (w972674 F N hL γ) fun c => hj c
  rw [he, w410702]

def w358619 (N' : v752461 L t) (γ : Ω ≃ₐ[N.1] Ω) : N'.1 →ₐ[L⟮t⟯] Ω :=
  ((γ.restrictScalars L⟮t⟯ : Ω ≃ₐ[L⟮t⟯] Ω) : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val

theorem w625217 [w030724 Ω F] (hB : v696127 L t) (hD : w451606) (x : F) :
    (Set.range fun γ : Ω ≃ₐ[N.1] Ω => w006153 F N hA hL γ x).Finite := by
  obtain ⟨N', hN'⟩ := w586748 hA hL hB hD x
  have := N'.2
  have key : ∀ γ δ, w358619 N' γ = w358619 N' δ →
      w006153 F N hA hL γ x = w006153 F N hA hL δ x := by
    intro γ δ h
    have h1 : ∀ a ∈ N'.1, (δ⁻¹ * γ) a = a := by
      intro a ha
      have w970137 : γ a = δ a := DFunLike.congr_fun h ⟨a, ha⟩
      show δ.symm (γ a) = a
      rw [w970137, AlgEquiv.symm_apply_apply]
    have e : γ = δ * (δ⁻¹ * γ) := (mul_inv_cancel_left δ γ).symm
    rw [e, ← w311373, hN' _ h1]
  let φ : (N'.1 →ₐ[L⟮t⟯] Ω) → F := fun ψ =>
    w006153 F N hA hL (Classical.epsilon fun γ => w358619 N' γ = ψ) x
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨w358619 N' γ, key _ _ (Classical.epsilon_spec (p := fun δ => w358619 N' δ = w358619 N' γ) ⟨γ, rfl⟩)⟩

theorem w801437 [w030724 Ω F] (hB : v696127 L t) (hD : w451606) :
    ∃ y : F, (∀ c : Ω, y ≠ algebraMap Ω F c) ∧ ∀ γ, w006153 F N hA hL γ y = y := by
  obtain ⟨x, hx, -⟩ := w030724.w059386 (k := Ω) (F := F)
  set O := (w625217 hA hL hB hD x).toFinset with hO
  have hmem : ∀ y, y ∈ O ↔ ∃ γ, w006153 F N hA hL γ x = y := fun y => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  set P : F[X] := ∏ y ∈ O, (X - C y) with hP
  have w295639 : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have w432456 : P.eval x = 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_eq_zero ((hmem x).2 ⟨1, by rw [map_one]; rfl⟩) ?_
    rw [eval_sub, eval_X, eval_C, sub_self]
  have hfix : ∀ γ n, w006153 F N hA hL γ (P.coeff n) = P.coeff n := by
    intro γ n
    have w428092 : P.map (w006153 F N hA hL γ).toRingHom = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_nbij' (w006153 F N hA hL γ) (w006153 F N hA hL γ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ * δ, (w311373 hA hL γ δ x).symm⟩
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ⁻¹ * δ, (w311373 hA hL γ⁻¹ δ x).symm⟩
      · intro y _
        exact w468750 hA hL γ y
      · intro y _
        have hi := w468750 hA hL γ⁻¹ y
        rwa [inv_inv] at hi
      · intro y _
        rfl
    have hc := congrArg (fun p : F[X] => p.coeff n) w428092
    rw [coeff_map] at hc
    exact hc
  by_cases hc : ∀ n, P.coeff n ∈ Set.range (algebraMap Ω F)
  · exfalso
    obtain ⟨Q, hQ, -, w544475⟩ :=
      lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap Ω F) P).2 hc) w295639
    apply hx
    refine ⟨Q, w544475.ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hQ, w432456]
  · simp only [not_forall] at hc
    obtain ⟨n, hn⟩ := hc
    exact ⟨P.coeff n, fun c h => hn ⟨c, h.symm⟩, fun γ => hfix γ n⟩

end w088514

open w088514 in
theorem w017257 : w801575 := by
  intro w686387 hD L Ω F _ _ _ _ _ _ t hB N hA hL
  obtain ⟨y, hy, hfix⟩ := w801437 hA hL hB hD
  obtain ⟨D, hD1⟩ := w686387.w348956 Ω F y hy
  exact ⟨⟨N, ⟨y, D, hD1⟩, w006153 F N hA hL, w972674 F N hL, hfix, w586748 hA hL hB hD⟩, rfl⟩

end w439130.w902588.w647378
