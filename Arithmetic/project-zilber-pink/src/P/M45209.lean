import Mathlib
import P.M40699

namespace v648205

namespace w507089

namespace w836705

namespace v349236

namespace w574699

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem w774758 [IsGalois K M] {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (k : ℕ)
    (m : M) (h : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∃ y z : 𝓞 M, y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M)) :
    ∃ (t : 𝓞 K) (w : 𝓞 M), t ∉ p ∧
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ k) ∧
      algebraMap K M (t : K) * m = (w : M) := by
  classical
  have : p.IsMaximal := hp
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have w870902 : ∀ Q : Ideal (𝓞 M), Q ∈ p.primesOver (𝓞 M) ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
    intro Q
    constructor
    · rintro ⟨hQp, hQl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hQl.over.symm⟩
    · rintro ⟨w544475, w659561⟩
      exact ⟨w544475.isPrime, ⟨w659561.symm⟩⟩
  set S : Finset (Ideal (𝓞 M)) := (IsDedekindDomain.primesOver_finite p (𝓞 M)).toFinset with w677583
  have w092814 : ∀ Q, Q ∈ S ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := fun Q => by
    rw [w677583, Set.Finite.mem_toFinset]
    exact w870902 Q
  have h' : ∀ Q : Ideal (𝓞 M), ∃ y z : 𝓞 M,
      Q ∈ S → y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M) := by
    intro Q
    by_cases hQ : Q ∈ S
    · obtain ⟨y, z, h1, h2, h3⟩ := h Q ((w092814 Q).1 hQ).1 ((w092814 Q).1 hQ).2
      exact ⟨y, z, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hQ⟩
  choose y z hyz using h'
  have he : ∀ Q ∈ S, ∃ e : 𝓞 M, e ∈ ∏ Q' ∈ S.erase Q, Q' ^ (k + 1) ∧ e ∉ Q := by
    intro Q hQ
    have w544475 := ((w092814 Q).1 hQ).1
    have hnle : ¬ (∏ Q' ∈ S.erase Q, Q' ^ (k + 1)) ≤ Q := by
      rw [Ideal.IsPrime.prod_le w544475.isPrime]
      rintro ⟨Q', hQ', hle⟩
      have h1 : Q' ≤ Q := Ideal.IsPrime.le_of_pow_le (hP := w544475.isPrime) hle
      exact (Finset.ne_of_mem_erase hQ')
        ((((w092814 Q').1 (Finset.mem_of_mem_erase hQ')).1).eq_of_le w544475.ne_top h1)
    obtain ⟨e, he1, w441559⟩ := SetLike.not_le_iff_exists.1 hnle
    exact ⟨e, he1, w441559⟩
  choose! e he using he
  have w513829 : ∀ Q ∈ S, ∀ Q' ∈ S, Q' ≠ Q → e Q' ∈ Q ^ (k + 1) := by
    intro Q hQ Q' hQ' w713276
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q'' => Q'' ^ (k + 1))
      (Finset.mem_erase.2 ⟨w713276.symm, hQ⟩)) (he Q' hQ').1
  set Y : 𝓞 M := ∑ Q ∈ S, e Q * y Q with hY
  set W : 𝓞 M := ∑ Q ∈ S, e Q * z Q with hW
  have hWY : (W : M) = m * (Y : M) := by
    rw [hW, hY]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h3 := (hyz Q hQ).2.2
    linear_combination (-((e Q : 𝓞 M) : M)) * h3
  have w538395 : ∀ Q ∈ S, Y ∉ Q := by
    intro Q hQ w703501
    have w544475 := ((w092814 Q).1 hQ).1
    have w220781 : ∑ Q' ∈ S.erase Q, e Q' * y Q' ∈ Q :=
      Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
        (Ideal.pow_le_self (Nat.succ_ne_zero k)
          (w513829 Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
    rw [hY, ← Finset.add_sum_erase _ _ hQ] at w703501
    have h2 : e Q * y Q ∈ Q := by
      have h3 := Q.sub_mem w703501 w220781
      simpa using h3
    rcases w544475.isPrime.mem_or_mem h2 with h3 | h3
    · exact (he Q hQ).2 h3
    · exact (hyz Q hQ).1 h3
  have w447747 : ∀ Q ∈ S, W ∈ Q ^ k := by
    intro Q hQ
    rw [hW, ← Finset.add_sum_erase _ _ hQ]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hyz Q hQ).2.1) ?_
    exact Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.le_succ k)
        (w513829 Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ Y =
      algebraMap (𝓞 K) (𝓞 M) t := ⟨_, prod_galRestrict_eq_norm (𝓞 K) K M (𝓞 M) Y⟩
  have hdvd : Y ∣ algebraMap (𝓞 K) (𝓞 M) t := by
    rw [← ht]
    have h1 := Finset.dvd_prod_of_mem (fun σ : Gal(M/K) => galRestrict (𝓞 K) K M (𝓞 M) σ Y)
      (Finset.mem_univ 1)
    simpa using h1
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨t, W * c, ?_, fun Q w544475 w659561 => Ideal.mul_mem_right _ _ (w447747 Q ((w092814 Q).2 ⟨w544475, w659561⟩)), ?_⟩
  · intro htp
    obtain ⟨w828684, w356388, w744995⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have w527747 : w828684.under (𝓞 K) = p := w744995.over.symm
    have hmem : algebraMap (𝓞 K) (𝓞 M) t ∈ w828684 := by
      rw [← w527747] at htp
      exact Ideal.mem_comap.1 htp
    rw [← ht] at hmem
    obtain ⟨σ, -, hσ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := w356388.isPrime)).1 hmem
    set w413276 : Ideal (𝓞 M) := w828684.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with w146387
    have w524204 : w413276.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (EquivLike.surjective _)
    have w258191 : w413276.under (𝓞 K) = p := by
      rw [← w527747]
      ext x
      change algebraMap (𝓞 K) (𝓞 M) x ∈ w413276 ↔ algebraMap (𝓞 K) (𝓞 M) x ∈ w828684
      rw [w146387, Ideal.mem_comap, AlgEquiv.commutes]
    exact w538395 w413276 ((w092814 w413276).2 ⟨w524204, w258191⟩) (Ideal.mem_comap.2 hσ)
  · have h1 : algebraMap K M (t : K) = ((algebraMap (𝓞 K) (𝓞 M) t : 𝓞 M) : M) := rfl
    rw [h1, hc, show ((Y * c : 𝓞 M) : M) = (Y : M) * (c : M) from rfl,
      show ((W * c : 𝓞 M) : M) = (W : M) * (c : M) from rfl, hWY]
    ring

end w574699

end v349236

end w836705

end w507089

end v648205
