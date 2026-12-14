import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w265216 {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : Submodule ℤ (ι → ℤ))
    {m : ℤ} (hm : 0 < m) (hΛ : ∀ v : ι → ℤ, m • v ∈ Λ) (n : ℤ) :
    ∃ b : ι → (ι → ℤ), (∀ i, b i ∈ Λ) ∧
      ∀ (c : ι → ℤ) (w : ι → ℤ), w ∈ Λ → ∑ i, c i • b i = n • w → ∀ i, n ∣ c i := by
  classical
  obtain ⟨k, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) Λ
  have hk : k = Fintype.card ι := by
    apply le_antisymm
    · have h1 := Submodule.finrank_le Λ
      rw [Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card] at h1
      simpa using h1
    · have hli : LinearIndependent ℤ (fun i : ι => (⟨m • Pi.single i 1, hΛ _⟩ : Λ)) := by
        apply LinearIndependent.of_comp Λ.subtype
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have hj := congrFun hg j
        simp [Finset.sum_apply, Pi.single_apply] at hj
        rcases hj with hj | hj
        · exact hj
        · exact absurd hj hm.ne'
      have h2 := hli.fintype_card_le_finrank
      rw [Module.finrank_eq_card_basis B] at h2
      simpa using h2
  let e : ι ≃ Fin k := Fintype.equivFinOfCardEq hk.symm
  refine ⟨fun i => (B (e i) : ι → ℤ), fun i => (B (e i)).2, ?_⟩
  intro c w hw hsum i
  have key : (∑ j, c j • B (e j) : Λ) = n • (⟨w, hw⟩ : Λ) := by
    apply Subtype.ext
    simpa using hsum
  have h3 : B.repr (∑ j, c j • B (e j)) (e i) = B.repr (n • (⟨w, hw⟩ : Λ)) (e i) := by
    rw [key]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply', Finsupp.smul_apply,
    Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
  exact ⟨_, h3⟩

end

end v648205.w538264.w107924
