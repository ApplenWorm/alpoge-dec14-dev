import Mathlib
import P.M33870
import P.M20871
import P.M58045
import P.M85065

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

private lemma w212280 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (T : Set (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal) (n : ℕ)
    (F : ℕ → ℝ) (hF0 : ∀ N : ℕ, n < N → F N = 0) (w936847 : ∀ N : ℕ, 0 ≤ F N) :
    (Module.finrank K M : ℝ) * ∑ᶠ v ∈ T, F (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ w : HeightOneSpectrum (𝓞 M), F (Ideal.absNorm w.asIdeal) := by
  classical
  have w539050 := v481545.w919143 (K := K) n
  have w170259 := v481545.w919143 (K := M) n
  set w219243 := w539050.toFinset with hSK
  set w481345 := w170259.toFinset with hSM
  set A := w219243.filter (· ∈ T) with hA
  set U : HeightOneSpectrum (𝓞 K) → Finset (HeightOneSpectrum (𝓞 M)) :=
    fun v => w481345.filter (fun w => w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)) with hU
  have hL : ∑ᶠ v ∈ T, F (Ideal.absNorm v.asIdeal) = ∑ v ∈ A, F (Ideal.absNorm v.asIdeal) := by
    apply finsum_mem_eq_sum_of_subset
    · rintro v ⟨w674706, w573381⟩
      rw [Function.mem_support] at w573381
      rw [Finset.mem_coe, hA, Finset.mem_filter, hSK, Set.Finite.mem_toFinset]
      refine ⟨?_, w674706⟩
      by_contra h
      have h' : n < Ideal.absNorm v.asIdeal := by simpa using h
      exact w573381 (hF0 _ h')
    · intro v w573381
      rw [Finset.mem_coe, hA, Finset.mem_filter] at w573381
      exact w573381.2
  have hR : ∑ᶠ w : HeightOneSpectrum (𝓞 M), F (Ideal.absNorm w.asIdeal) =
      ∑ w ∈ w481345, F (Ideal.absNorm w.asIdeal) := by
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [Function.mem_support] at hw
    rw [Finset.mem_coe, hSM, Set.Finite.mem_toFinset]
    by_contra h
    have h' : n < Ideal.absNorm w.asIdeal := by simpa using h
    exact hw (hF0 _ h')
  have hcard : ∀ v ∈ A, (U v).card = Module.finrank K M := by
    intro v w573381
    rw [hA, Finset.mem_filter, hSK, Set.Finite.mem_toFinset] at w573381
    have w865778 : Ideal.absNorm v.asIdeal ≤ n := by simpa using w573381.1
    have w181343 : ((U v : Finset _) : Set (HeightOneSpectrum (𝓞 M))) =
        {w | w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)} := by
      ext w
      rw [Finset.mem_coe, hU, Finset.mem_filter, hSM, Set.Finite.mem_toFinset]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        have : Ideal.absNorm w.asIdeal ≤ n := by rw [(hT v w573381.2).2 _ h]; exact w865778
        simpa using this
    have w102701 : HeightOneSpectrum.asIdeal '' {w : HeightOneSpectrum (𝓞 M) |
        w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)} = v.asIdeal.primesOver (𝓞 M) := by
      ext P
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hP
        exact ⟨⟨P, hP.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP⟩, hP, rfl⟩
    rw [← Set.ncard_coe_finset, w181343, ← Set.ncard_image_of_injective _
      (fun a b h => HeightOneSpectrum.ext h), w102701, (hT v w573381.2).1]
  have hsum : ∀ v ∈ A, ∑ w ∈ U v, F (Ideal.absNorm w.asIdeal) =
      (Module.finrank K M : ℝ) * F (Ideal.absNorm v.asIdeal) := by
    intro v w573381
    have w674706 : v ∈ T := (Finset.mem_filter.mp w573381).2
    rw [Finset.sum_congr rfl (g := fun _ => F (Ideal.absNorm v.asIdeal)), Finset.sum_const,
      hcard v w573381, nsmul_eq_mul]
    intro w hw
    rw [(hT v w674706).2 _ (Finset.mem_filter.mp hw).2]
  have hdisj : (A : Set (HeightOneSpectrum (𝓞 K))).PairwiseDisjoint U := by
    intro v _ v' _ w713276
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    apply w713276
    have h1 := ((Finset.mem_filter.mp hw).2.2).over
    have h2 := ((Finset.mem_filter.mp hw').2.2).over
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hsub : A.biUnion U ⊆ w481345 := by
    intro w hw
    obtain ⟨v, -, hw⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp hw).1
  rw [hL, hR, Finset.mul_sum]
  calc ∑ v ∈ A, (Module.finrank K M : ℝ) * F (Ideal.absNorm v.asIdeal)
      = ∑ v ∈ A, ∑ w ∈ U v, F (Ideal.absNorm w.asIdeal) :=
        Finset.sum_congr rfl (fun v w573381 => (hsum v w573381).symm)
    _ = ∑ w ∈ A.biUnion U, F (Ideal.absNorm w.asIdeal) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ w ∈ w481345, F (Ideal.absNorm w.asIdeal) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => w936847 _)

open scoped Classical in
theorem w601063 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (T : Set (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal) (n : ℕ) :
    (Module.finrank K M : ℝ) * ∑ᶠ v ∈ T, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      v481545.w253713 M n := by
  have h0 : ∀ N : ℕ, n < N →
      (∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) = 0 := by
    intro N hN
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs with heq
    swap
    · rfl
    exfalso
    have w578897 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have := Nat.le_self_pow w578897 N
    omega
  have hnn : ∀ N : ℕ, 0 ≤ (∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) := by
    intro N
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact Real.log_natCast_nonneg N
    · exact le_refl 0
  exact w212280 K M T hT n
    (fun N => ∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) h0 hnn

end

end w636409
end v648205
