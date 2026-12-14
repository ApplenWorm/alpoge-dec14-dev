import Mathlib
import P.M33870
import P.M96595
import P.M35599
import P.M23285
import P.M79085
import P.M88879
import P.M76263
import P.M20776
import P.M34319
import P.M92301
import P.M90195
import P.M27342

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma w556067 {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (w217862 : ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal)
    (w860678 : ¬ w988379 K F p.asIdeal) :
    (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card = Module.finrank K F ∧
      ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F), Ideal.absNorm P = Ideal.absNorm p.asIdeal := by
  obtain ⟨Q, hQ, hN⟩ := w217862
  have w527694 : p.asIdeal.IsMaximal := p.isMaximal
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  have hqm : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have h1 := Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))
  rw [hN] at h1
  have hqp : Q.under (𝓞 K) = p.asIdeal := by
    have hle : Q.under (𝓞 K) ≤ p.asIdeal := by
      have : (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) ≤ p.asIdeal := h1.ge
      have hpp : p.asIdeal.IsPrime := w527694.isPrime
      exact Ideal.IsPrime.le_of_pow_le this
    exact hqm.eq_of_le w527694.ne_top hle
  have hlo : Q.LiesOver p.asIdeal := ⟨hqp.symm⟩
  have hf1 : Q.inertiaDeg (𝓞 K) = 1 := by
    rw [hqp] at h1
    have h2 : Ideal.absNorm p.asIdeal ^ Q.inertiaDeg (𝓞 K) = Ideal.absNorm p.asIdeal ^ 1 := by
      rw [pow_one, ← map_pow, ← h1]
    have h3 : 2 ≤ Ideal.absNorm p.asIdeal := by
      have a1 : Ideal.absNorm p.asIdeal ≠ 0 := by
        rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have a2 : Ideal.absNorm p.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]; exact w527694.ne_top
      omega
    exact Nat.pow_right_injective h3 h2
  have w350974 : Q.inertia Gal(F/K) = ⊥ := by
    by_contra h
    exact w860678 ⟨Q, hQ, hqp, h⟩
  have he1 : Q.ramificationIdx (𝓞 K) = 1 := (w636409.w561362).mp w350974
  have w771404 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 F) Gal(F/K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(F/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(F/K), he1, hf1, mul_one, mul_one,
    IsGalois.card_aut_eq_finrank] at w771404
  refine ⟨?_, ?_⟩
  · rw [← w771404, ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0]
  · intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    have w022361 : P.IsMaximal := hPp.isMaximal hP0
    have e1 := Ideal.relNorm_eq_pow_of_isMaximal P p.asIdeal
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal P Q Gal(F/K), hf1, pow_one] at e1
    rw [← Ideal.absNorm_relNorm (R := 𝓞 K) (S := 𝓞 F) (I := P), e1]

private lemma w281298 (R : Type) [CommRing R] [IsDedekindDomain R] :
    Function.Injective (fun v : IsDedekindDomain.HeightOneSpectrum R => v.asIdeal) :=
  fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h

private lemma w147048 {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℝ)
    (hnorm : ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F),
      Ideal.absNorm P = Ideal.absNorm p.asIdeal) :
    ∑ P ∈ (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).preimage
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
        ((w281298 (𝓞 F)).injOn),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
      ((IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card : ℝ) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  rw [Finset.sum_preimage (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) _ _
    (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))]
  · rw [Finset.sum_congr rfl (fun P hP => by rw [hnorm P hP]), Finset.sum_const, nsmul_eq_mul]
  · intro I hI hr
    exfalso
    apply hr
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hI
    obtain ⟨hIp, w246029⟩ := hI
    exact ⟨⟨I, hIp, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 I⟩, rfl⟩

private lemma w022935 {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (A : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hA : ∀ p ∈ A, (∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal) ∧
      ¬ w988379 K F p.asIdeal) (s : ℝ) (hs : 1 < s) :
    (Module.finrank K F : ℝ) * A.primeIdealZetaSum s ≤
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).primeIdealZetaSum s := by
  classical
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    ← tsum_mul_left,
    tsum_univ fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)]
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) (fun u => ?_)
  let fib : A → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := fun p =>
    (IsDedekindDomain.primesOverFinset p.1.asIdeal (𝓞 F)).preimage
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
      ((w281298 (𝓞 F)).injOn)
  have w220495 : ∀ p : A, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s) =
      ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    intro p
    obtain ⟨hc, hn⟩ := w556067 p.1 (hA p.1 p.2).1 (hA p.1 p.2).2
    rw [w147048 p.1 s hn, hc]
  have hdisj : (u : Set A).PairwiseDisjoint fib := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun P hP hQ => hpq ?_
    simp only [fib, Finset.mem_preimage] at hP hQ
    rw [IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot] at hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff q.1.ne_bot] at hQ
    obtain ⟨_, hPl⟩ := hP
    obtain ⟨_, hQl⟩ := hQ
    have e1 := Ideal.over_def P.asIdeal p.1.asIdeal
    have e2 := Ideal.over_def P.asIdeal q.1.asIdeal
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (e1.trans e2.symm))
  calc ∑ p ∈ u, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s)
        = ∑ p ∈ u, ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          Finset.sum_congr rfl fun p _ => w220495 p
    _ = ∑ P ∈ u.biUnion fib, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (v043024.w366413 F hs).sum_le_tsum _ (fun _ _ => by positivity)


theorem w543703 {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Module.finrank K F : ℝ) * (v043024.w514429 K F m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  classical
  obtain ⟨C1, h1⟩ := v043024.w308771 F
  obtain ⟨w171972, h2⟩ := v043024.w323878 F
  obtain ⟨w534748, h3⟩ := v043024.w427309 F
  obtain ⟨w790561, h4⟩ := v043024.w166300 (K := K) (M := F) hm
  obtain ⟨w998768, h5⟩ := w763134.w691118 F
  obtain ⟨R, hR⟩ := w836705.w613759 (K := K) (M := F)
  set B : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := {v | w988379 K F v.asIdeal}
    with hB
  have hBf : B.Finite := by
    refine (R.finite_toSet.preimage (w281298 (𝓞 K)).injOn).subset ?_
    intro v w573381
    exact (hR v.asIdeal).mpr ⟨v.isMaximal, w573381⟩
  set n : ℝ := (Module.finrank K F : ℝ) with hn
  have w143865 : 0 ≤ n := by positivity
  refine ⟨|C1| + |w171972| + |w534748| + |w790561| + |w998768| + n * B.ncard, ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with s hsC hs
  obtain ⟨_, _, habs⟩ := hsC
  have hs : 1 < s := hs
  set S := v043024.w514429 K F m
  set L := Real.log (1 / (s - 1))
  set U := (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
  set w682678 := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | (Ideal.absNorm P.asIdeal).Prime}
  set w328453 := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | ¬ (Ideal.absNorm P.asIdeal).Prime}
  have hU : U.primeIdealZetaSum s ≤ w682678.primeIdealZetaSum s + w328453.primeIdealZetaSum s := by
    calc U.primeIdealZetaSum s ≤ (w682678 ∪ w328453).primeIdealZetaSum s :=
          v043024.w353716 (fun P _ => by
            by_cases h : (Ideal.absNorm P.asIdeal).Prime
            · exact Or.inl h
            · exact Or.inr h) hs
      _ ≤ _ := v043024.w201455 _ _ hs
  have w800715 : L - n * S.primeIdealZetaSum s ≤ |C1| + |w171972| + |w534748| + |w790561| := by
    have a := (h2 s hs).2.2
    have b := h3 s hs
    have c := h4 s hs
    have d := (abs_sub_le_iff.mp habs).2
    linarith [le_abs_self C1, le_abs_self w171972, le_abs_self w534748, le_abs_self w790561]
  have w974735 : n * S.primeIdealZetaSum s - L ≤ |C1| + |w998768| + n * B.ncard := by
    have hsub : S ⊆ (S \ B) ∪ B := fun v w573381 => by
      by_cases h : v ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨w573381, h⟩
    have e1 : S.primeIdealZetaSum s ≤ (S \ B).primeIdealZetaSum s + B.primeIdealZetaSum s :=
      (v043024.w353716 hsub hs).trans (v043024.w201455 _ _ hs)
    have e2 : B.primeIdealZetaSum s ≤ B.ncard :=
      NumberField.Set.primeIdealZetaSum_le_card_of_finite hBf (by linarith)
    have w694113 : n * (S \ B).primeIdealZetaSum s ≤ U.primeIdealZetaSum s :=
      w022935 (S \ B) (fun p hp => ⟨hp.1.2, hp.2⟩) s hs
    have w033666 := h5 s hs
    have d := (abs_sub_le_iff.mp habs).1
    have w574061 : n * S.primeIdealZetaSum s ≤ n * (S \ B).primeIdealZetaSum s + n * B.ncard := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) w143865
    linarith [le_abs_self C1, le_abs_self w998768]
  have hB0 : 0 ≤ n * (B.ncard : ℝ) := mul_nonneg w143865 (Nat.cast_nonneg _)
  rw [abs_sub_le_iff]
  constructor
  · linarith [abs_nonneg w171972, abs_nonneg w534748, abs_nonneg w790561]
  · linarith [abs_nonneg w998768, hB0]

end

end w507089

end v648205
