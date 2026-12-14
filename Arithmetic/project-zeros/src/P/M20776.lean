import Mathlib
import P.M33870
import P.M23285

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

private lemma w750368 {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ Ideal.absNorm v.asIdeal = q ^ f ∧ (q : 𝓞 K) ∈ v.asIdeal := by
  classical
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact h0)
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  obtain ⟨n, hp, hn⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) (ringChar (𝓞 K ⧸ v.asIdeal))
  refine ⟨ringChar (𝓞 K ⧸ v.asIdeal), n, hp, n.pos, ?_, ?_⟩
  · rw [← hcard, Nat.card_eq_fintype_card, hn]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar

private lemma w413016 {K : Type*} [Field K] [NumberField K] (r : 𝓞 K)
    (s : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∈ s, r ∈ v.asIdeal) :
    ∏ v ∈ s, Ideal.absNorm v.asIdeal ∣ (Algebra.norm ℤ r).natAbs := by
  have hp : (s : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).Pairwise
      (Function.onFun IsCoprime fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) := by
    intro v _ w _ hvw
    show IsCoprime v.asIdeal w.asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    exact v.isMaximal.coprime_of_ne w.isMaximal
      (fun h => hvw (IsDedekindDomain.HeightOneSpectrum.ext h))
  have hle : Ideal.span {r} ≤ ∏ v ∈ s, v.asIdeal := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hp, Ideal.span_singleton_le_iff_mem]
    simp only [Submodule.mem_iInf]
    exact fun v w573381 => hs v w573381
  have h := Ideal.absNorm_dvd_absNorm_of_le hle
  rwa [map_prod, Ideal.absNorm_span_singleton] at h

private lemma w821350 {K : Type*} [Field K] [NumberField K] (q : ℕ)
    (hq : q.Prime) (s : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v ∈ s, q ∣ Ideal.absNorm v.asIdeal) :
    s.card ≤ Module.finrank ℚ K := by
  have hmem : ∀ v ∈ s, (q : 𝓞 K) ∈ v.asIdeal := by
    intro v w573381
    obtain ⟨q', f, hq', hf, he, hqv⟩ := w750368 v
    have h := hs v w573381
    rw [he] at h
    have := (Nat.prime_dvd_prime_iff_eq hq hq').1 (hq.dvd_of_dvd_pow h)
    subst this
    exact hqv
  have hd := w413016 (q : 𝓞 K) s hmem
  have hnorm : (Algebra.norm ℤ (q : 𝓞 K)).natAbs = q ^ Module.finrank ℚ K := by
    have h1 : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
    rw [h1, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hnorm] at hd
  have hle : q ^ s.card ≤ ∏ v ∈ s, Ideal.absNorm v.asIdeal := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun v w573381 => ?_
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) (hs v w573381)
  have h2 := le_trans hle (Nat.le_of_dvd (pow_pos hq.pos _) hd)
  exact (Nat.pow_le_pow_iff_right hq.two_le).1 h2

private lemma w464464 {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (w573381 : ¬ (Ideal.absNorm v.asIdeal).Prime) :
    (Ideal.absNorm v.asIdeal).minFac.Prime ∧
      (Ideal.absNorm v.asIdeal).minFac ∣ Ideal.absNorm v.asIdeal ∧
      ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
  obtain ⟨q, f, hq, hf, he, -⟩ := w750368 v
  have hf2 : 2 ≤ f := by
    by_contra hlt
    have : f = 1 := by omega
    subst this
    exact w573381 (by rw [he, pow_one]; exact hq)
  have w159613 : (Ideal.absNorm v.asIdeal).minFac = q := by
    rw [he]; exact hq.pow_minFac hf.ne'
  rw [w159613]
  refine ⟨hq, by rw [he]; exact dvd_pow_self q hf.ne', ?_⟩
  rw [he]
  exact_mod_cast Nat.pow_le_pow_right hq.pos hf2

theorem w427309 (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) | ¬ (Ideal.absNorm P.asIdeal).Prime}.primeIdealZetaSum s ≤ C := by
  classical
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  refine ⟨Module.finrank ℚ M * ∑' n : ℕ, 1 / (n : ℝ) ^ 2, fun s hs => ?_⟩
  set T := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) | ¬ (Ideal.absNorm P.asIdeal).Prime}
  unfold Set.primeIdealZetaSum
  refine Real.tsum_le_of_sum_le (fun P => by positivity) (fun t => ?_)
  let g : T → ℕ := fun P => (Ideal.absNorm P.1.asIdeal).minFac
  have hg : ∀ P : T, (g P).Prime ∧ g P ∣ Ideal.absNorm P.1.asIdeal ∧
      ((g P : ℕ) : ℝ) ^ 2 ≤ (Ideal.absNorm P.1.asIdeal : ℝ) := fun P => w464464 P.1 P.2
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := t.image g)
    (fun x hx => Finset.mem_image_of_mem g hx)]
  calc ∑ q ∈ t.image g, ∑ P ∈ t with g P = q, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)
      ≤ ∑ q ∈ t.image g, (Module.finrank ℚ M : ℝ) * (1 / (q : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨P0, -, hP0⟩ := Finset.mem_image.1 hq
        have hqp : q.Prime := hP0 ▸ (hg P0).1
        have w094685 : (0 : ℝ) < (q : ℝ) ^ 2 := by
          have : (0 : ℝ) < q := by exact_mod_cast hqp.pos
          positivity
        have w220495 : ∀ P ∈ t.filter (fun P => g P = q),
            (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) ≤ 1 / (q : ℝ) ^ 2 := by
          intro P hP
          have hgq : g P = q := (Finset.mem_filter.1 hP).2
          have h2 := (hg P).2.2
          rw [hgq] at h2
          have hN1 : (1 : ℝ) ≤ (Ideal.absNorm P.1.asIdeal : ℝ) := by
            have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
              nlinarith
            linarith
          calc (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)
              ≤ (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
            _ = (Ideal.absNorm P.1.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
            _ ≤ ((q : ℝ) ^ 2)⁻¹ := inv_anti₀ w094685 h2
            _ = 1 / (q : ℝ) ^ 2 := (one_div _).symm
        have hcard : (t.filter (fun P => g P = q)).card ≤ Module.finrank ℚ M := by
          rw [← Finset.card_map (Function.Embedding.subtype _)]
          refine w821350 q hqp _ ?_
          intro v w573381
          obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 w573381
          have hgq : g P = q := (Finset.mem_filter.1 hP).2
          rw [← hgq]
          exact (hg P).2.1
        calc ∑ P ∈ t with g P = q, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)
            ≤ (t.filter (fun P => g P = q)).card • (1 / (q : ℝ) ^ 2) :=
              Finset.sum_le_card_nsmul _ _ _ w220495
          _ = ((t.filter (fun P => g P = q)).card : ℝ) * (1 / (q : ℝ) ^ 2) := nsmul_eq_mul _ _
          _ ≤ (Module.finrank ℚ M : ℝ) * (1 / (q : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (Module.finrank ℚ M : ℝ) * ∑ q ∈ t.image g, 1 / (q : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ M : ℝ) * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun i _ => by positivity))
          (Nat.cast_nonneg _)

end v043024

end w507089

end v648205
