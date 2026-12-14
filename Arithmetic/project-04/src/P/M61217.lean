module
public import P.M46644

@[expose] public section

namespace w387988.w875162.w457474

open w351061 Real Module Matrix Complex
open scoped Classical

namespace w646026

theorem w556791 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

theorem w427357 (w961347 : w970252) {p : ℕ} [Fact p.Prime] {Λ : PeriodPair}
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin 2 → ZMod p)) (w418967 : w707386 Λ)
    (h0 : ∀ j, 0 ∉ T j) (hdisj : ∀ j k, j ≠ k → Disjoint (T j) (T k)) :
    ∑ j, ‖w396804 Λ (T j)‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
  have hU : (0 : Fin 2 → ZMod p) ∉ Finset.univ.biUnion T := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact h0
  have w286148 : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint T :=
    fun j _ k _ hjk => hdisj j k hjk
  calc ∑ j, ‖w396804 Λ (T j)‖
      ≤ ∑ j, ∑ a ∈ T j, ‖6 * Λ.weierstrassP (w030968 Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ a ∈ Finset.univ.biUnion T, ‖6 * Λ.weierstrassP (w030968 Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        (Finset.sum_biUnion w286148).symm
    _ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := w961347 p Λ _ w418967 hU

theorem w361890 {ι : Type} [Fintype ι] (f : ι → ℝ) (B : ℝ) (hf : ∀ j, 0 ≤ f j)
    (hB : ∑ j, f j ≤ B) : ∑ j, f j ^ 2 ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => hf j).trans hB
  calc ∑ j, f j ^ 2 ≤ ∑ j, B * f j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : f j ≤ B := (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)).trans hB
        nlinarith [hf j]
    _ = B * ∑ j, f j := by rw [Finset.mul_sum]
    _ ≤ B * B := mul_le_mul_of_nonneg_left hB hB0
    _ = B ^ 2 := by ring

theorem w401410 {c s n d B P : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hB : 0 < B) (hP : 0 < P) (hrank : c ^ 2 * d ≤ s * (c * B ^ 2)) (w619423 : P * B ^ 2 ≤ 10 ^ 4 * c * n * d) :
    P ≤ 10 ^ 4 * s * n := by
  have w347809 : 0 < B ^ 2 := by positivity
  rcases hc.eq_or_lt with h | h
  · subst h
    have : P * B ^ 2 ≤ 0 := by simpa using w619423
    nlinarith [mul_pos hP w347809]
  · have hcd : c * d ≤ s * B ^ 2 := by
      have : c * (c * d) ≤ c * (s * B ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h
    have : P * B ^ 2 ≤ (10 ^ 4 * s * n) * B ^ 2 := by
      calc P * B ^ 2 ≤ 10 ^ 4 * c * n * d := w619423
        _ = 10 ^ 4 * n * (c * d) := by ring
        _ ≤ 10 ^ 4 * n * (s * B ^ 2) := by gcongr
        _ = (10 ^ 4 * s * n) * B ^ 2 := by ring
    exact le_of_mul_le_mul_right this w347809

end w646026

open w646026 in
theorem w843267 : w348765 := by
  intro w418712 w961347 p _ Λ A ι _ S x δ w418967 h0 w081924 hmul hdisj hdiag w619423
  set B : ℝ := 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4
  obtain ⟨s, hli, w592256⟩ :=
    w418712 ι (Matrix (Fin 2) (Fin 2) (ZMod p)) (fun i m => w396804 Λ (S i m)) x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hB : 0 < B := by
    have : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (w556791 Λ)
    positivity
  have w908846 : ∀ i, ∑ j, ‖w396804 Λ (S i (x j))‖ ^ 2 ≤ B ^ 2 := fun i =>
    w361890 _ _ (fun _ => norm_nonneg _)
      (w427357 w961347 (fun j => S i (x j)) w418967 (fun j => h0 i _) (hdisj i))
  have htrace : ∑ i, w396804 Λ (S i (x i)) = (Fintype.card ι : ℂ) * δ := by
    simp [hdiag]
  have hrank : ((Fintype.card ι : ℝ)) ^ 2 * ‖δ‖ ^ 2 ≤ s.card * (Fintype.card ι * B ^ 2) := by
    have h1 : ‖∑ i, w396804 Λ (S i (x i))‖ ^ 2 = (Fintype.card ι : ℝ) ^ 2 * ‖δ‖ ^ 2 := by
      rw [htrace, norm_mul, Complex.norm_natCast, mul_pow]
    have h2 : ∑ i, ∑ j, ‖w396804 Λ (S i (x j))‖ ^ 2 ≤ Fintype.card ι * B ^ 2 := by
      calc ∑ i, ∑ j, ‖w396804 Λ (S i (x j))‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 :=
            Finset.sum_le_sum fun i _ => w908846 i
        _ = Fintype.card ι * B ^ 2 := by simp
    rw [← h1]
    exact w592256.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have w725415 : (p : ℝ) ^ 4 ≤ 10 ^ 4 * s.card * A.ncard :=
    w401410 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB
      (by positivity) hrank w619423
  refine ⟨s.card, fun k => S (s.equivFin.symm k), by exact_mod_cast w725415, fun k m => h0 _ m,
    fun k m a ha => w081924 _ m a ha, fun k m g hg hu => hmul _ m g hg hu, ?_⟩
  exact hli.comp _ s.equivFin.symm.injective

end w387988.w875162.w457474
