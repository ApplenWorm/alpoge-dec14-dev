import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w011058

open IsDedekindDomain

lemma v959814 {L : Type} [Field L] [NumberField L] (Q : HeightOneSpectrum (𝓞 L))
    (x : L) (h : FinitePlace.mk Q x ≤ 1) : Q.valuation L x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
  exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal Q)).1
    (by exact_mod_cast h)

lemma w768259 {L : Type} [Field L] [NumberField L] (Q : HeightOneSpectrum (𝓞 L))
    (z : 𝓞 L) : FinitePlace.mk Q (algebraMap (𝓞 L) L z) < 1 ↔ z ∈ Q.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_lt_one_iff_mem (K := L) (v := Q) z

lemma w804644 {L : Type} [Field L] [NumberField L] (Q : HeightOneSpectrum (𝓞 L))
    (z : 𝓞 L) : FinitePlace.mk Q (algebraMap (𝓞 L) L z) = 1 ↔ z ∉ Q.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_eq_one_iff_notMem (K := L) (v := Q) z

lemma w325632 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (Q : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L)
    (hσ : σ ∈ Q.asIdeal.inertia (L ≃ₐ[F] L)) (x y : L) (hxy : σ x = y)
    (hx : FinitePlace.mk Q x ≤ 1) (hy : FinitePlace.mk Q y ≤ 1)
    (hd : FinitePlace.mk Q (y - x) = 1) : False := by
  obtain ⟨n, d, hnd⟩ := Q.exists_primeCompl_mul_eq_of_integer x (v959814 Q x hx)
  obtain ⟨m, e, w049095⟩ := Q.exists_primeCompl_mul_eq_of_integer y (v959814 Q y hy)
  set D : 𝓞 L := (d : 𝓞 L) * e with hD
  have w655617 : D ∉ Q.asIdeal := (Q.asIdeal.primeCompl.mul_mem d.2 e.2 : _)
  set a : 𝓞 L := n * e
  set b : 𝓞 L := m * d
  have ha : algebraMap (𝓞 L) L a = x * algebraMap (𝓞 L) L D := by
    simp only [a, D, map_mul, ← hnd]; ring
  have hb : algebraMap (𝓞 L) L b = y * algebraMap (𝓞 L) L D := by
    simp only [b, D, map_mul, ← w049095]; ring
  have w387345 : ∀ z : 𝓞 L, algebraMap (𝓞 L) L (σ • z) = σ (algebraMap (𝓞 L) L z) := fun z => rfl
  have key : D * (σ • a) = (σ • D) * b := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_mul, w387345, ha, hb, map_mul, hxy]; ring
  have hmem : D * (b - a) ∈ Q.asIdeal := by
    have h1 := (Ideal.mem_inertia.1 hσ) a
    have h2 := (Ideal.mem_inertia.1 hσ) D
    have : D * (b - a) = D * (σ • a - a) - (σ • D - D) * b := by
      linear_combination (-1 : 𝓞 L) * key
    rw [this]
    exact Q.asIdeal.sub_mem (Q.asIdeal.mul_mem_left _ h1) (Q.asIdeal.mul_mem_right _ h2)
  have hba : b - a ∈ Q.asIdeal :=
    (Q.isPrime.mem_or_mem hmem).resolve_left w655617
  have hlt := (w768259 Q (b - a)).2 hba
  have heq := (w804644 Q D).2 w655617
  have : algebraMap (𝓞 L) L (b - a) = (y - x) * algebraMap (𝓞 L) L D := by
    rw [map_sub, ha, hb]; ring
  rw [this, map_mul, hd, heq] at hlt
  norm_num at hlt

end w011058

theorem w011058 : w522663 := by
  intro F L _ _ _ _ _ _ d β w hadj hstab hβ
  classical
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hPp
  have hp0 : w.maximalIdeal.asIdeal ≠ ⊥ := w.maximalIdeal.ne_bot
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
  let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨P, inferInstance, hP0⟩
  have hQ : FinitePlace.mk Q ∈ v834982 L {w} := by
    refine ⟨w, rfl, ?_⟩
    rw [FinitePlace.maximalIdeal_mk]
    exact (Ideal.LiesOver.over (P := P) (p := w.maximalIdeal.asIdeal)).symm
  have hI : ∀ σ ∈ P.inertia (L ≃ₐ[F] L), σ = 1 := by
    intro σ hσ
    have hfix : ∀ i, σ (β i) = β i := by
      intro i
      obtain ⟨j, hj⟩ := hstab σ i
      by_contra w713276
      have hij : j ≠ i := fun h => w713276 (by rw [← hj, h])
      exact w011058.w325632 Q σ hσ (β i) (β j) hj.symm
        ((hβ _ hQ i).1) ((hβ _ hQ j).1) ((hβ _ hQ j).2 i hij)
    have w322553 : Algebra.adjoin F (Set.range β) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hadj]
      exact IntermediateField.top_toSubalgebra
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top w322553
    rintro _ ⟨i, rfl⟩
    exact hfix i
  have hcard : Nat.card (P.inertia (L ≃ₐ[F] L)) = 1 := by
    rw [Subgroup.card_eq_one, eq_bot_iff]
    intro σ hσ
    exact (Subgroup.mem_bot).2 (hI σ hσ)
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx w.maximalIdeal.asIdeal P (L ≃ₐ[F] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) w.maximalIdeal.asIdeal P, hcard]

end w439130.w705092.v746865
