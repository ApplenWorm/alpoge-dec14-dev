import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial Matrix
open scoped NNReal

theorem w619960 {X k G : Type} [Field k] [Fintype G] [DecidableEq G] (f : G → X → k)
    (hf : LinearIndependent k f) : ∃ x : G → X, IsUnit (Matrix.of fun σ τ => f σ (x τ)) := by
  classical
  let E : X → (G → k) := fun x σ => f σ x
  have w477261 : Submodule.span k (Set.range E) = ⊤ := by
    by_contra w713276
    obtain ⟨φ, w018247, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr w713276)
    apply w018247
    have w605702 : ∀ σ, φ (fun j => if σ = j then (1 : k) else 0 : G → k) = 0 := by
      have := Fintype.linearIndependent_iff.mp hf (fun σ => φ (fun j => if σ = j then (1 : k) else 0 : G → k)) (by
        funext x
        have hx : φ (E x) = 0 := hφ (Submodule.subset_span ⟨x, rfl⟩)
        rw [LinearMap.pi_apply_eq_sum_univ] at hx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Eq.trans ?_ hx
        exact Finset.sum_congr rfl fun σ _ => by simp only [E, smul_eq_mul]; ring)
      exact this
    refine LinearMap.ext fun c => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [w605702]
  obtain ⟨s, hs, w217862, hli⟩ := exists_linearIndependent (K := k) (t := Set.range E)
  rw [w477261] at w217862
  let B := Basis.mk hli (by rw [Subtype.range_coe]; exact w217862.ge)
  haveI : Fintype s := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card s = Fintype.card G := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let eq : G ≃ s := Fintype.equivOfCardEq hcard.symm
  have hx : ∀ τ, ∃ x, E x = (eq τ : G → k) := fun τ => hs (eq τ).2
  choose x hx using hx
  refine ⟨x, Matrix.linearIndependent_cols_iff_isUnit.mp ?_⟩
  have : (Matrix.of fun σ τ => f σ (x τ)).col = fun τ => (eq τ : G → k) := by
    funext τ
    rw [← hx τ]
    rfl
  rw [this]
  exact hli.comp _ eq.injective

theorem w879442 {Ω K F : Type} [Field Ω] [Field K] [Field F] [Algebra Ω K] [Algebra K F]
    [Algebra Ω F] [IsScalarTower Ω K F] (g : F ≃ₐ[K] F) (n : ℕ) (x : F) :
    ((g.restrictScalars Ω) ^ n) x = (g ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, ih, pow_succ, AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply]

theorem w957803 : w694358 := by
  intro hN L Ω F _ _ _ _ _ b hb K _ _ _ _ _ _ ι _ _ v w₀ hinj w855606 w264725
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  letI : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
  have hw : ∀ j r, v j (algebraMap K F r) = w₀ r := fun j r => (w264725 (v j)).mpr ⟨j, rfl⟩ r
  have w513829 : ∀ (i : ι) (σ : F ≃ₐ[K] F), ∃ j, ∀ a, v j a = v i (σ a) := by
    intro i σ
    obtain ⟨j, hj⟩ := (w264725 ((v i).comap (σ : F →+* F))).mp (fun r => by
      rw [Valuation.comap_apply, RingHom.coe_coe, AlgEquiv.commutes, hw])
    exact ⟨j, fun a => by rw [hj]; rfl⟩
  choose J hJ' using w513829
  set R := (v i0).valuationSubring
  have hmem : ∀ (σ : F ≃ₐ[K] F) (a : F), (∀ j, v j a ≤ 1) → σ a ∈ R := fun σ a ha => by
    show v i0 (σ a) ≤ 1
    rw [← hJ' i0 σ a]
    exact ha _
  have hmax : ∀ a : R, a ∈ IsLocalRing.maximalIdeal R ↔ v i0 a < 1 := fun a => by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact ((v i0).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  let O : Submonoid F :=
    { carrier := {a | ∀ j, v j a ≤ 1}
      mul_mem' := fun {a a'} ha ha' j => by
        rw [map_mul]
        exact mul_le_one₀ (ha j) zero_le (ha' j)
      one_mem' := fun j => by simp }
  let χ : (F ≃ₐ[K] F) → (O →* IsLocalRing.ResidueField R) := fun σ =>
    { toFun := fun a => IsLocalRing.residue R ⟨σ a, hmem σ a a.2⟩
      map_one' := by
        rw [show (⟨σ ((1 : O) : F), hmem σ _ (1 : O).2⟩ : R) = 1 from Subtype.ext (by simp)]
        exact map_one _
      map_mul' := fun a a' => by
        rw [← map_mul]
        congr 1
        exact Subtype.ext (by simp) }
  have hχ : Function.Injective χ := by
    intro σ τ h
    by_contra w713276
    set g := τ⁻¹ * σ
    have hg1 : g ≠ 1 := fun h1 => w713276 (inv_mul_eq_one.mp h1).symm
    have hfin : IsOfFinOrder (g.restrictScalars Ω) := by
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card (F ≃ₐ[K] F), Fintype.card_pos, ?_⟩
      exact AlgEquiv.ext fun x => by rw [w879442, pow_card_eq_one]; rfl
    have hne1 : g.restrictScalars Ω ≠ 1 := fun h1 => hg1 (AlgEquiv.ext fun x => by
      have := AlgEquiv.congr_fun h1 x
      simpa using this)
    obtain ⟨a, w278159, w350689⟩ := hN L Ω F b hb ι v hinj w855606 (g.restrictScalars Ω) hfin hne1 (J i0 τ)
      ⟨J i0 σ, fun a => by
        rw [hJ', hJ', AlgEquiv.restrictScalars_apply]
        simp [g, AlgEquiv.mul_apply]⟩
    rw [hJ', AlgEquiv.restrictScalars_apply, map_sub] at w350689
    have hga : τ (g a) = σ a := by simp [g, AlgEquiv.mul_apply]
    rw [hga] at w350689
    have h2 := DFunLike.congr_fun h ⟨a, w278159⟩
    change IsLocalRing.residue R ⟨σ a, _⟩ = IsLocalRing.residue R ⟨τ a, _⟩ at h2
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmax] at h2
    change v i0 (σ a - τ a) < 1 at h2
    rw [w350689] at h2
    exact lt_irrefl _ h2
  have hli := (linearIndependent_monoidHom O (IsLocalRing.ResidueField R)).comp χ hχ
  obtain ⟨x, hx⟩ := w619960 (fun σ => ⇑(χ σ)) hli
  let e : (F ≃ₐ[K] F) → F := fun τ => (x τ : F)
  let A' : Matrix (F ≃ₐ[K] F) (F ≃ₐ[K] F) R := Matrix.of fun σ τ => ⟨σ (e τ), hmem σ _ (x τ).2⟩
  let A : Matrix (F ≃ₐ[K] F) (F ≃ₐ[K] F) F := Matrix.of fun σ τ => σ (e τ)
  have w732227 : R.subtype.mapMatrix A' = A := Matrix.ext fun σ τ => rfl
  have hres : (IsLocalRing.residue R).mapMatrix A' = Matrix.of fun σ τ => χ σ (x τ) := Matrix.ext fun σ τ => rfl
  have w557112 : v i0 A.det = 1 := by
    have h1 : IsLocalRing.residue R A'.det ≠ 0 := by
      rw [RingHom.map_det, hres]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hx).ne_zero
    rw [Ne, IsLocalRing.residue_eq_zero_iff, hmax] at h1
    have h2 : v i0 (A'.det : F) ≤ 1 := A'.det.2
    rw [← w732227, ← RingHom.map_det]
    exact le_antisymm h2 (not_lt.mp h1)
  have hadj : ∀ σ τ, v i0 (A.adjugate σ τ) ≤ 1 := fun σ τ => by
    rw [← w732227, ← RingHom.map_adjugate]
    exact (A'.adjugate σ τ).2
  have hiso : ∀ a : (F ≃ₐ[K] F) → K, w223440 v (∑ τ, a τ • e τ) = Finset.univ.sup fun τ => w₀ (a τ) := by
    intro a
    apply le_antisymm
    · rw [w246239]
      intro j
      refine Valuation.map_sum_le _ fun τ _ => ?_
      rw [Algebra.smul_def, map_mul, hw]
      calc w₀ (a τ) * v j (e τ) ≤ w₀ (a τ) * 1 := by gcongr; exact (x τ).2 j
        _ ≤ _ := by rw [mul_one]; exact Finset.le_sup (f := fun τ => w₀ (a τ)) (Finset.mem_univ τ)
    · refine Finset.sup_le fun w416359 _ => ?_
      set y := ∑ τ, a τ • e τ
      let c : (F ≃ₐ[K] F) → F := fun τ => algebraMap K F (a τ)
      have w539986 : A *ᵥ c = fun σ => σ y := by
        funext σ
        simp only [Matrix.mulVec, dotProduct, A, c, y, Matrix.of_apply, map_sum, Algebra.smul_def]
        exact Finset.sum_congr rfl fun τ _ => by rw [map_mul, AlgEquiv.commutes, mul_comm]
      have w652731 : A.adjugate *ᵥ (fun σ => σ y) = A.det • c := by
        rw [← w539986, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h1 := congrFun w652731 w416359
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, c] at h1
      calc w₀ (a w416359) = v i0 (A.det * algebraMap K F (a w416359)) := by rw [map_mul, w557112, one_mul, hw]
        _ = v i0 (∑ σ, A.adjugate w416359 σ * σ y) := by rw [h1]
        _ ≤ w223440 v y := Valuation.map_sum_le _ fun σ _ => by
            rw [map_mul]
            calc v i0 (A.adjugate w416359 σ) * v i0 (σ y) ≤ 1 * v i0 (σ      y) := by gcongr; exact hadj w416359 σ
              _ = v (J i0 σ) y := by rw [one_mul, hJ']
              _ ≤ w223440 v y := w123788 v y _
  let eqv : Fin (Fintype.card (F ≃ₐ[K] F)) ≃ (F ≃ₐ[K] F) := (Fintype.equivFin _).symm
  have hsup : ∀ g : (F ≃ₐ[K] F) → ℝ≥0, Finset.univ.sup (fun i => g (eqv i)) = Finset.univ.sup g := fun g =>
    le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := g) (Finset.mem_univ _))
      (Finset.sup_le fun τ _ => by simpa using Finset.le_sup (f := fun i => g (eqv i)) (Finset.mem_univ (eqv.symm τ)))
  have w041700 : w430315 w₀ (w223440 v) fun i => e (eqv i) := by
    intro a
    have h1 := hiso fun τ => a (eqv.symm τ)
    rw [← hsup] at h1
    simp only [Equiv.symm_apply_apply] at h1
    rw [← h1]
    congr 1
    exact (Equiv.sum_comp eqv (fun τ => a (eqv.symm τ) • e τ)).symm.trans (by simp) |>.symm
  refine ⟨_, _, ?_, w041700⟩
  have w382661 : LinearIndependent K fun i => e (eqv i) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have h1 := w041700 g
    rw [hg] at h1
    have h2 : w223440 v (0 : F) = 0 := le_antisymm (w246239.mpr fun j => by simp) zero_le
    rw [h2] at h1
    have h3 : w₀ (g i) = 0 := le_antisymm (h1 ▸ Finset.le_sup (f := fun i => w₀ (g i)) (Finset.mem_univ i)) zero_le
    exact (Valuation.zero_iff w₀).mp h3
  refine w382661.span_eq_top_of_card_eq_finrank' ?_
  rw [Fintype.card_fin, ← IsGalois.card_aut_eq_finrank K F, Nat.card_eq_fintype_card]

end w439130.w902588.w984841
