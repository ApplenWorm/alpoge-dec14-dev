import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

namespace w527873

variable {F K : Type} [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] {n : ℕ}

theorem w813375 [NumberField F] (a : w687479) (h : ∀ γ : w687479 ≃ₐ[F] w687479, γ a = a) :
    w231743 F a := by
  have : IsScalarTower ℚ F w687479 := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F w687479 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F w687479 := ⟨inferInstance, inferInstance⟩
  have : IsGalois F w687479 := IsAlgClosure.isGalois F w687479
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed a).2 h)
  exact ⟨c, hc⟩

theorem w208015 (C : w209440 F K n) (γ : w687479 ≃ₐ[F] w687479) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → w687479) (he : ∀ i, C.v542217 F (e i)) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, C.w144029, he i γ (fun c => γ.commutes c), ← Algebra.smul_def]

theorem coeff [NumberField F] (C : w209440 F K n) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → w687479) (hl : LinearIndependent w687479 e) (he : ∀ i, C.v542217 F (e i))
    (hs : C.v542217 F (∑ i, a i • e i)) (i : ι) : w231743 F (a i) := by
  apply w813375
  intro γ
  have h1 := hs γ (fun c => γ.commutes c)
  rw [w208015 C γ e a he] at h1
  have h2 : ∑ j, (γ (a j) - a j) • e j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hl _ h2 i)

theorem v255836 [NumberField F] (C : w209440 F K n) {r : ℕ} (a : Fin r → w687479) (ψ : Fin r → K)
    (ha : LinearIndependent F a) (hψ : ∀ i, C.v542217 F (ψ i)) (hs : ∑ i, a i • ψ i = 0)
    (i : Fin r) : ψ i = 0 := by
  obtain ⟨κ, f, hf, w477261, hli⟩ := exists_linearIndependent' w687479 ψ
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have w354342 : ∀ i, ∃ c : κ → w687479, ∑ j, c j • (ψ ∘ f) j = ψ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun w687479).1 (w477261 ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using w354342
  have w660186 : ∀ i j, w231743 F (c i j) := fun i j =>
    coeff C (ψ ∘ f) (c i) hli (fun j => hψ _) (by rw [hc i]; exact hψ i) j
  choose d hd using w660186
  have h3 : ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j = 0 := by
    calc ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j
          = ∑ i, a i • ∑ j, c i j • (ψ ∘ f) j := by
          simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ i, a i • ψ i := Finset.sum_congr rfl fun i _ => by rw [hc i]
      _ = 0 := hs
  have h4 : ∀ j, ∑ i, d i j • a i = 0 := fun j => by
    have := Fintype.linearIndependent_iff.1 hli _ h3 j
    simp only [Algebra.smul_def]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg (· * a i) (hd i j)).trans (mul_comm _ _)
  have h5 : ∀ j, c i j = 0 := fun j => by
    rw [← hd i j, Fintype.linearIndependent_iff.1 ha _ (h4 j) i]
    simp
  rw [← hc i]
  simp [h5]

theorem w962947 [w030724 w687479 K] (hc : w325526) (C : w209440 F K n) (X : Frame w687479 K)
    (hx : C.v542217 F X.x) (γ : w687479 ≃ₐ[F] w687479) (φ : K) :
    C.ρ γ (X.D φ) = X.D (C.ρ γ φ) := by
  set σ := C.ρ γ with hσ
  have w890153 : ∀ c : w687479, σ.symm (algebraMap w687479 K (γ c)) = algebraMap w687479 K c := fun c => by
    rw [RingEquiv.symm_apply_eq, hσ, C.w144029]
  let L : K →ₗ[w687479] K :=
    { toFun := fun u => σ.symm (X.D (σ u))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun c u => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [map_mul, hσ, C.w144029, ← hσ, Derivation.leibniz, X.D.map_algebraMap, smul_zero,
          add_zero, smul_eq_mul, map_mul, w890153] }
  let D' : Derivation w687479 K K := Derivation.mk' L fun u v => by
    show σ.symm (X.D (σ (u * v))) = u • σ.symm (X.D (σ v)) + v • σ.symm (X.D (σ u))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]
  have w228860 : D' X.x = 1 := by
    show σ.symm (X.D (σ X.x)) = 1
    rw [hσ, hx γ (fun c => γ.commutes c), X.hD, map_one]
  have hD := hc.w302471 w687479 K X.D D' X.x X.hD
  rw [w228860, one_smul] at hD
  have h1 : σ.symm (X.D (σ φ)) = X.D φ := by
    show D' φ = X.D φ
    rw [hD]
  rw [← h1, RingEquiv.apply_symm_apply]

end w527873

theorem w527873 : w934456 := by
  intro hc _ F K _ _ _ _ _ _ n C
  exact ⟨fun X hx γ φ => w527873.w962947 hc C X hx γ φ,
    fun r e a hl he hs i => w527873.coeff C e a hl he hs i,
    fun r a ψ ha hψ hs i => w527873.v255836 C a ψ ha hψ hs i⟩

end w439130.w893729.v010040
