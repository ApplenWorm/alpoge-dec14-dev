import P.M66415
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open MvPolynomial

namespace w439130.w705092.Core

private def w346957 {n : ℕ} (ξ η : w772194.v506607 n) : MvPolynomial (Fin n) ℂ :=
  open Classical in
  if h : ∃ j, η j ≠ ξ j then X h.choose - C (η h.choose) else 1

private lemma w146832 {n : ℕ} (ξ η : w772194.v506607 n) : eval ξ (w346957 ξ η) ≠ 0 := by
  unfold w346957
  split_ifs with h
  · simpa [sub_eq_zero] using (h.choose_spec).symm
  · simp

private lemma w098491 {n : ℕ} {ξ η : w772194.v506607 n} (w713276 : η ≠ ξ) :
    eval η (w346957 ξ η) = 0 := by
  have h : ∃ j, η j ≠ ξ j := Function.ne_iff.mp w713276
  simp [w346957, h]

theorem w205978 : w417523 := by
  intro w912555 n r Y _ U g hU hg hfin x hx
  classical
  obtain ⟨I, w102701, w477261⟩ := w912555 n r Y U g hU hg
  set ξ := U.p x
  have hS : (U.p '' {z ∈ U.Ω | ∀ i, g i z = 0}).Finite := hfin.image _
  set s : MvPolynomial (Fin n) ℂ := ∏ η ∈ hS.toFinset, w346957 ξ η with hs
  have w677388 : eval ξ s ≠ 0 := by
    rw [hs, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun η _ => w146832 ξ η
  have w689906 : eval ξ U.Δ ≠ 0 := hU.2.1 x hx
  have w062432 : ∀ k, U.Δ * s * (MvPolynomial.X k - C (ξ k)) ∈ I.radical := by
    intro k
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro ζ hζ
    rw [mem_zeroLocus_iff] at hζ
    by_cases w854223 : eval ζ U.Δ = 0
    · simp [w854223]
    have hmem : ζ ∈ U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} := by
      rw [w102701]
      exact ⟨w854223, hζ⟩
    by_cases w315134 : ζ = ξ
    · simp [w315134]
    have : eval ζ s = 0 := by
      rw [hs, map_prod]
      exact Finset.prod_eq_zero (hS.mem_toFinset.mpr hmem) (w098491 w315134)
    simp [this]
  choose m hm using fun k => (w062432 k)
  set E := ∑ k, m k
  refine ⟨E, (U.Δ * s) ^ E, ?_, fun k => ?_⟩
  · rw [map_pow, map_mul]
    exact pow_ne_zero _ (mul_ne_zero w689906 w677388)
  · have w703215 : (U.Δ * s) ^ E * (MvPolynomial.X k - C (ξ k)) ^ E ∈ I := by
      rw [← mul_pow]
      exact I.pow_mem_of_pow_mem (hm k) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    obtain ⟨a, ha, heq⟩ := w477261 _ w703215
    refine ⟨a, ha, fun z hz => ?_⟩
    rw [← heq z hz]
    simp

end w439130.w705092.Core
