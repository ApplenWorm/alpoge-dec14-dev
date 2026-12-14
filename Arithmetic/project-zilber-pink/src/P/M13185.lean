import P.M82089
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open Polynomial
section w443735
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : w148367 n)
variable [CharZero K]
end w443735
theorem w588662 [w399838.T.Sc] : w581521.w608183.T.w681509 := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨w747348, hinv⟩ := w659968 v L ok
  have w277002 : (0 : ℝ) ≤ b := by linarith
  have hA : w779333 v b (ad L K h) := w666541 v L w277002 hb
  refine ⟨aeval (ad L K h) (w475357 (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [w475357, map_sum]
    refine Finset.sum_induction _ (w779333 v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg w277002])
      fun i hi => ?_
    have w894497 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem w894497, Int.card_Icc]; omega
    have := w474574 v (mul_nonneg w277002 w277002) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have w187398 := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have w172974 := Finset.mem_Icc.1 w894497
      exact w548523 v w747348 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [w767011 hy', w090490 _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := w377612 L hz (by simpa using hI) hy
      subst this; simp
end w581521.w608183
