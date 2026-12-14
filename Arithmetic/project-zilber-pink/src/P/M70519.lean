import Mathlib
import P.M30228
import P.M49813
import P.M51919
import P.M45720
import P.M45209
import P.M72070
import P.M45257

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem w586279 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) (c : ℕ) (h1 : (1 : (v.adicCompletion K ⊗[K] M)) ∈ w502884 K M v α (-(c : ℤ)))
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ w502884 K M v α i → y ∈ w502884 K M v α j →
      x * y ∈ w502884 K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) :
    let W : Subgroup Mˣ := (w925005 K M v α j).comap
      (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom)
    (∀ σ : Gal(M/K), ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W) ∧
    (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → W ≤ w186004 M Q 0) ∧
    ∃ k : ℕ, (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal), w186004 M Q k) ≤ W := by
  intro W
  classical
  obtain ⟨B, hB, w523046⟩ := w118398 (v := v) α hα
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b : Module.Basis Gal(M/K) K M := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ τ, b τ = τ α := fun τ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have w721131 : ∀ (m : M) τ, B.repr ((1 : v.adicCompletion K) ⊗ₜ[K] m) τ =
      algebraMap K (v.adicCompletion K) (b.repr m τ) := by
    intro m τ
    have hsum : (1 : v.adicCompletion K) ⊗ₜ[K] m =
        ∑ σ, algebraMap K (v.adicCompletion K) (b.repr m σ) • B σ := by
      conv_lhs => rw [← b.sum_repr m]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hB σ, TensorProduct.tmul_smul, algebraMap_smul, hb σ]
    rw [hsum, B.repr_sum_self]
  have w107972 : ∀ a : K, Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a := fun a =>
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v a
  have hmem : ∀ (m : M) (i : ℤ), (1 : v.adicCompletion K) ⊗ₜ[K] m ∈ w502884 K M v α i ↔
      ∀ τ, v.valuation K (b.repr m τ) ≤ w419925 i := by
    intro m i
    rw [w523046]
    simp only [w721131, w107972]
  have hWl : ∀ y : Mˣ, y ∈ W ↔ (1 : v.adicCompletion K) ⊗ₜ[K] ((y : M) - 1) ∈ w502884 K M v α j := by
    intro y
    change Units.map _ y ∈ w925005 K M v α j ↔ _
    rw [w484331 α hα c hmul j hj]
    simp only [Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_toMonoidHom,
      Algebra.TensorProduct.includeRight_apply]
    rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]
    rfl
  have hW : ∀ y : Mˣ, y ∈ W ↔ ∀ τ, v.valuation K (b.repr ((y : M) - 1) τ) ≤ w419925 j := by
    intro y
    rw [hWl, hmem]
  have hcoe : ∀ r : 𝓞 K, algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) r) =
      algebraMap K M (algebraMap (𝓞 K) K r) := fun r => rfl
  have w354342 : w419925 j < 1 := by
    unfold w419925
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
    omega
  refine ⟨fun σ w hw => ?_, fun Q hQ hQp => ?_, ?_⟩
  · rw [hWl] at hw ⊢
    have hact : (1 : v.adicCompletion K) ⊗ₜ[K] ((Units.map (σ : M →* M) w : M) - 1) =
        v089970 K M (v.adicCompletion K) σ ((1 : v.adicCompletion K) ⊗ₜ[K] ((w : M) - 1)) := by
      simp [v089970, map_sub]
    rw [hact]
    exact w521856 α σ j _ hw
  · intro y hy
    rw [hW] at hy
    have w894379 : ∀ r : 𝓞 K, r ∈ v.asIdeal → algebraMap (𝓞 K) (𝓞 M) r ∈ Q := by
      intro r hr
      rw [← hQp] at hr
      exact hr
    have key : ∀ s : Finset Gal(M/K), ∃ (t : 𝓞 K) (z : 𝓞 M), t ∉ v.asIdeal ∧ z ∈ Q ∧
        algebraMap K M (t : K) * (∑ τ ∈ s, b.repr ((y : M) - 1) τ • τ α) = (z : M) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, 0, v.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr, Q.zero_mem, by simp⟩
      | insert τ s hτ ih =>
        obtain ⟨t, z, ht, hz, w285409⟩ := ih
        have hle : v.valuation K (b.repr ((y : M) - 1) τ) ≤ 1 := (hy τ).trans w354342.le
        obtain ⟨n, d, hnd⟩ :=
          IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v _ hle
        have w110546 : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr d.2
        have hn : n ∈ v.asIdeal := by
          rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
          have := congrArg (v.valuation K) hnd
          rw [map_mul, w110546, mul_one] at this
          change v.valuation K (algebraMap (𝓞 K) K n) < 1
          rw [← this]
          exact (hy τ).trans_lt w354342
        have w561636 : IsIntegral ℤ (τ α) := hint.map (τ : M →ₐ[K] M)
        refine ⟨t * d, z * algebraMap (𝓞 K) (𝓞 M) d + algebraMap (𝓞 K) (𝓞 M) (t * n) * ⟨τ α, w561636⟩,
          ?_, ?_, ?_⟩
        · intro hmem
          rcases v.isPrime.mem_or_mem hmem with h | h
          · exact ht h
          · exact d.2 h
        · exact Q.add_mem (Q.mul_mem_right _ hz) (Q.mul_mem_right _ (w894379 _ (v.asIdeal.mul_mem_left _ hn)))
        · have w005494 := congrArg (algebraMap K M) hnd
          rw [map_mul] at w005494
          rw [Finset.sum_insert hτ]
          simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, hcoe, RingOfIntegers.map_mk,
            Algebra.smul_def] at w285409 w005494 ⊢
          have hp : (algebraMap (𝓞 M) M) ((algebraMap (𝓞 K) (𝓞 M)) t * (algebraMap (𝓞 K) (𝓞 M)) n *
              ⟨τ α, w561636⟩) = algebraMap K M (algebraMap (𝓞 K) K t) *
              algebraMap K M (algebraMap (𝓞 K) K n) * τ α := rfl
          linear_combination (algebraMap K M (algebraMap (𝓞 K) K d)) * w285409 +
            (algebraMap K M (algebraMap (𝓞 K) K t) * τ α) * w005494 - hp
    obtain ⟨t, z, ht, hz, w285409⟩ := key Finset.univ
    have hsum : (∑ τ ∈ Finset.univ, b.repr ((y : M) - 1) τ • τ α) = (y : M) - 1 := by
      conv_rhs => rw [← b.sum_repr ((y : M) - 1)]
      simp only [hb]
    rw [hsum] at w285409
    have w351318 : algebraMap (𝓞 K) (𝓞 M) t ∉ Q := by
      intro h
      apply ht
      rw [← hQp]
      exact h
    apply Subgroup.subset_closure
    refine ⟨z + algebraMap (𝓞 K) (𝓞 M) t, algebraMap (𝓞 K) (𝓞 M) t, ?_, w351318, ?_, by simp⟩
    · intro h
      exact w351318 (by simpa using Q.sub_mem h hz)
    · simp only [RingOfIntegers.coe_eq_algebraMap, map_add, hcoe] at w285409 ⊢
      rw [← w285409]
      ring
  · obtain ⟨N, hN⟩ := w574699.w359454 (M := M) v.isMaximal v.ne_bot
    obtain ⟨e, he⟩ := w574699.w143969 b v
    refine ⟨N * (j + e).toNat, fun y hy => ?_⟩
    rw [hW]
    have hloc : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal →
        ∃ y' z : 𝓞 M, y' ∉ Q ∧ z ∈ Q ^ (N * (j + e).toNat) ∧ ((y : M) - 1) * (y' : M) = (z : M) := by
      intro Q hQ hQp
      have w879846 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy Q) ⟨hQ, hQp⟩
      haveI := hQ.isPrime
      obtain ⟨x, y', hx, hy', hxy, hsub⟩ := (w306059 Q _ y).mp w879846
      refine ⟨y', x - y', hy', hsub, ?_⟩
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hxy ⊢
      rw [sub_mul, one_mul, hxy]
    obtain ⟨t, w, ht, hw, w895881⟩ := w574699.w774758 v.isMaximal _ _ hloc
    have w554065 := hN _ w hw
    intro τ
    have h2 := he _ w w554065 τ
    rw [← w895881, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] at h2
    have w038255 : v.valuation K (t : K) = 1 := by
      rw [RingOfIntegers.coe_eq_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr ht
    rw [w038255, one_mul] at h2
    refine h2.trans ?_
    unfold w419925
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
    omega

end v349236

end w836705

end w507089

end v648205
