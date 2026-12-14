module
public import P.M43861
public import P.M82843
public import P.M94072

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private lemma w753691 (v : FinitePlace ℚ) :
    ∃ p : ℕ, p.Prime ∧ ∀ k : ℤ, v (k : ℚ) = 1 ↔ ¬ (p : ℤ) ∣ k := by
  obtain ⟨e, he⟩ := w439130.V.w564828.v786994.w745143
  refine ⟨e v, (e v).2, fun k => ?_⟩
  have := Fact.mk (e v).2
  rw [(he v).2]
  simp only [w439130.V.w564828.w440787, Option.elim_some]
  rw [← Rat.cast_one (α := ℝ), Rat.cast_inj, padicNorm.int_eq_one_iff]

private lemma w470184 {n : ℕ} (v : FinitePlace ℚ) (a : Fin (n + 1) → ℤ)
    (hg : Finset.univ.gcd a = 1) : w369295 v (fun i => (a i : ℚ)) = 1 := by
  obtain ⟨p, hp, w573381⟩ := w753691 v
  obtain ⟨i₀, hi₀⟩ : ∃ i, v (a i : ℚ) = 1 := by
    by_contra h
    simp only [not_exists] at h
    have hdvd : (p : ℤ) ∣ Finset.univ.gcd a :=
      Finset.dvd_gcd fun i _ => not_not.1 fun hn => h i ((w573381 _).2 hn)
    rw [hg] at hdvd
    have h1 : p ∣ 1 := by exact_mod_cast hdvd
    exact hp.not_dvd_one h1
  apply le_antisymm
  · exact ciSup_le fun i => w155657 v (a i)
  · have h := le_ciSup (Set.finite_range fun i => v (a i : ℚ)).bddAbove i₀
    rw [hi₀] at h
    exact h

private lemma w409494 (m : ℕ) (hm0 : m ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ), w285502 T = (w182909 m : ℝ) ∧
      ∀ v : FinitePlace ℚ, v ∉ T → ∀ k : ℤ,
        (∀ p : ℕ, p.Prime → p ∣ k.natAbs → p ∣ m) → v (k : ℚ) = 1 := by
  obtain ⟨e, he⟩ := w439130.V.w564828.v786994.w745143
  let f : {p // p ∈ m.primeFactors} ↪ FinitePlace ℚ :=
    ⟨fun p => e.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩,
      fun p q h => Subtype.ext (congrArg (fun r : Nat.Primes => (r : ℕ)) (e.symm.injective h))⟩
  refine ⟨m.primeFactors.attach.map f, ?_, ?_⟩
  · unfold w285502 w182909
    rw [Finset.prod_map, Nat.cast_prod, ← Finset.prod_attach m.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [(he _).1]
    exact congrArg (fun r : Nat.Primes => ((r : ℕ) : ℝ)) (e.apply_symm_apply _)
  · intro v w573381 k w157548
    have hp : (e v : ℕ).Prime := (e v).2
    have := Fact.mk hp
    rw [(he v).2]
    simp only [w439130.V.w564828.w440787, Option.elim_some]
    have hnd : ¬ ((e v : ℕ) : ℤ) ∣ k := by
      intro h
      apply w573381
      have hn : (e v : ℕ) ∣ m := w157548 _ hp (Int.natCast_dvd.1 h)
      exact Finset.mem_map.2 ⟨⟨e v, Nat.mem_primeFactors.2 ⟨hp, hn, hm0⟩⟩,
        Finset.mem_attach _ _, e.symm_apply_eq.2 rfl⟩
    rw [(padicNorm.int_eq_one_iff k).2 hnd]
    simp

private lemma w548359 (v : FinitePlace ℚ) :
    0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

theorem w397538 : w430728 := by
  intro n a hg ha0
  have hm0 : (∏ j, (a j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Int.natAbs_ne_zero.2 (ha0 j)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · have hw : ∀ w : InfinitePlace ℚ, w467041 w (fun i => (a i : ℚ)) ^ w.mult = w646365 a := fun w => by
      rw [w891259, pow_one, w554093]
    unfold v818239 w126728
    rw [finprod_congr fun v => w470184 v a hg, finprod_one, mul_one,
      Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
      w056465, pow_one, Module.finrank_self, Nat.cast_one, div_one]
  · obtain ⟨T, hT, hout⟩ := w409494 _ hm0
    have w313712 : ∀ v : FinitePlace ℚ, v ∉ T → ∀ j, v (a j : ℚ) = 1 := fun v w573381 j =>
      hout v w573381 (a j) fun p _ h =>
        h.trans (Finset.dvd_prod_of_mem (fun j => (a j).natAbs) (Finset.mem_univ j))
    have hsupp : Function.support (fun v : FinitePlace ℚ =>
        if ∃ i j, v (a i : ℚ) ≠ v (a j : ℚ) then
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ⊆ ↑T := by
      intro v w573381
      by_contra w674706
      apply w573381
      refine ite_eq_right_iff.2 fun h => absurd h ?_
      simp only [not_exists, not_not]
      intro i j
      rw [w313712 v w674706 i, w313712 v w674706 j]
    unfold w655385
    rw [Module.finrank_self, Nat.cast_one, div_one, finsum_eq_sum_of_support_subset _ hsupp]
    calc _ ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ => by
            split_ifs
            exacts [le_rfl, w548359 v]
      _ = Real.log (w285502 T) := by
          unfold w285502
          rw [Real.log_prod]
          intro v _
          exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'
      _ = Real.log (w182909 (∏ j, (a j).natAbs)) := by rw [hT]
  · have h : 0 < w182909 (∏ j, (a j).natAbs) :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast h
  · exact le_ciSup (Finite.bddAbove_range fun i => |(a i : ℝ)|) i

end w439130.v447140.v804606
