module
public import P.M35514

@[expose] public section

namespace w387988.w533159

open Module Polynomial

private noncomputable def w857356 {K : Type} [Field K] {M : ℕ} (n : ℕ)
    (w715738 : Fin M → K × K) :
    (degreeLT K (n + 1) × degreeLT K (n + 1)) →ₗ[K] Fin M → K :=
  LinearMap.pi fun i ↦
    (w715738 i).1 • (leval (w715738 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.fst K _ _) +
      leval (w715738 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.snd K _ _

private lemma w708772 {K : Type} [Field K] {M : ℕ} (n : ℕ) (w715738 : Fin M → K × K)
    (AB : degreeLT K (n + 1) × degreeLT K (n + 1)) (i : Fin M) :
    w857356 n w715738 AB i = w826430 AB.1 AB.2 (w715738 i).1 (w715738 i).2 := by
  simp [w857356, w826430, leval]

private lemma w428806 {K : Type} [Field K] {n : ℕ} {A : K[X]}
    (hA : A ∈ degreeLT K (n + 1)) : A.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hA
  exact natDegree_le_of_degree_le hA

theorem w137630 : w411447 := by
  intro K _ M n w715738 hM
  have hdim : finrank K (Fin M → K) <
      finrank K (degreeLT K (n + 1) × degreeLT K (n + 1)) := by
    rw [finrank_fin_fun, finrank_eq_card_basis (degreeLT.basisProd K (n + 1) (n + 1)),
      Fintype.card_fin]
    lia
  obtain ⟨⟨A, B⟩, w441061, w713276⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((w857356 n w715738).ker_ne_bot_of_finrank_lt hdim)
  refine ⟨A, B, ?_, w428806 A.2,
    w428806 B.2, fun i ↦ ?_⟩
  · by_contra! h
    exact w713276 (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · rw [← w708772 n w715738 (A, B) i, LinearMap.mem_ker.1 w441061, Pi.zero_apply]

end w387988.w533159
