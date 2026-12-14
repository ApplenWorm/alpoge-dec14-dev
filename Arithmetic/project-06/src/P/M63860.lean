module
public import P.M66912
public import P.M61091

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem w405643 (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    {w : HeightOneSpectrum (𝓞 L) | ∃ v ∈ S, w262961 w v}.Finite := by
  have hsub : {w : HeightOneSpectrum (𝓞 L) | ∃ v ∈ S, w262961 w v} ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum (𝓞 L) |
        w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L))} := by
    rintro w ⟨v, w573381, hw⟩
    refine Set.mem_biUnion w573381 ?_
    show w.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    exact hw.ge
  exact (hS.biUnion fun v _ => Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot v.ne_bot)).subset hsub

theorem w083205 [FiniteDimensional F L] (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (m : ℕ) (γ c : ℝ) (hγ : 0 ≤ γ) (good : Fin m → HeightOneSpectrum (𝓞 L) → Prop)
    (hcover : ∀ w v, v ∈ S → w262961 w v → ∃ k, good k w)
    (w907166 : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, w262961 w v
      then γ * w191320 (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ c) :
    γ * ((∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) ≤ m * c := by
  set G : Set (HeightOneSpectrum (𝓞 L)) := {w | ∃ v ∈ S, w262961 w v} with w281082
  have hG : G.Finite := w405643 (F := F) S hS
  set T := hG.toFinset with w954161
  have w795580 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  set g : Fin m → HeightOneSpectrum (𝓞 L) → ℝ := fun k w =>
    (if good k w ∧ ∃ v ∈ S, w262961 w v then γ * w191320 (F := F) w else 0) *
      log (Ideal.absNorm w.asIdeal) with hg
  have w060250 : ∀ k, ∑ᶠ w, g k w = ∑ w ∈ T, g k w := by
    intro k
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [w954161, Set.Finite.coe_toFinset]
    by_contra hwG
    apply hw
    have hn : ¬ (good k w ∧ ∃ v ∈ S, w262961 w v) := fun h => hwG h.2
    simp only [g]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), zero_mul]
  have hleft : ∑ᶠ (w : HeightOneSpectrum (𝓞 L)) (_ : ∃ v ∈ S, w262961 w v),
      (w191320 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
      ∑ w ∈ T, (w191320 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) :=
    finsum_mem_eq_finite_toFinset_sum _ hG
  have w167635 : ∀ w ∈ T, γ * ((w191320 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) ≤
      ∑ k, g k w := by
    intro w hw
    obtain ⟨v, w573381, hwv⟩ : w ∈ G := hG.mem_toFinset.mp hw
    obtain ⟨k, hk⟩ := hcover w v w573381 hwv
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ g j w := by
      intro j _
      simp only [g]
      split_ifs
      · exact mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg _)) (log_natCast_nonneg _)
      · simp
    calc γ * ((w191320 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) = g k w := by
          simp only [g]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (And.intro hk ⟨v, w573381, hwv⟩))]
          ring
      _ ≤ ∑ j, g j w := Finset.single_le_sum hnn (Finset.mem_univ k)
  rw [← w601929 (L := L) S hS, hleft, ← mul_div_assoc, Finset.mul_sum]
  calc (∑ w ∈ T, γ * ((w191320 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal))) /
        (finrank ℚ L : ℝ)
      ≤ (∑ w ∈ T, ∑ k, g k w) / (finrank ℚ L : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum w167635) w795580
    _ = ∑ k, (∑ᶠ w, g k w) / (finrank ℚ L : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        simp only [w060250]
    _ ≤ ∑ _k : Fin m, c := Finset.sum_le_sum fun k _ => w907166 k
    _ = m * c := by simp

end w387988
