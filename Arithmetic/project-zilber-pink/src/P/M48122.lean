module
public import P.M81457

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 v767560 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w775435 (N : Finset (OnePoint K)) (z z' : OnePoint K → w559729 M) {ξ : w250134 p M} (hξ : ξ.w106031)
    (s : OnePoint K) (x : w559729 M) {D δ ε ε' : ℝ} (hD : D ≤ w628217.w943908 N z' ξ) (hn : w225675 ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.v892529 s) x ≤ ε') :
    dist (w926984 p N z s) x ^ 2 ≤
      2 * (w225675 (v090231 p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * w225675 ξ + 2 * ε' ^ 2 := by
  have hs := (w518792 p N z).w822533 hξ
  have w303335 : 0 ≤ w225675 ξ := w603083 ξ
  have w795580 : w628217.w943908 N z' ξ - N.card * δ * w225675 ξ ≤ w628217.w943908 N z ξ := by
    unfold w628217.w943908
    have hsum : ∑ v ∈ N, w628217.v748064 v (z' v) ξ - ∑ v ∈ N, w628217.v748064 v (z v) ξ ≤ ∑ _v ∈ N, δ * w225675 ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v w573381 => ?_
      have h1 := w628217.w887848 (ξ := ξ) (s := v) (z := z' v) (z' := z v)
      have h2 : dist (z' v) (z v) ≤ δ := by rw [dist_comm]; exact hz v w573381
      nlinarith [dist_nonneg (x := z' v) (y := z v)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  have w423081 : dist (w926984 p N z s) x ≤ dist (v090231 p N z) ξ + ε' := by
    rw [← w865830 p N z s]
    calc dist ((v090231 p N z).v892529 s) x ≤ dist ((v090231 p N z).v892529 s) (ξ.v892529 s) + dist (ξ.v892529 s) x := dist_triangle _ _ _
      _ ≤ dist (v090231 p N z) ξ + ε' := add_le_add (w628217.w348189 _ _ _) hx
  have w579870 : 0 ≤ dist (w926984 p N z s) x := dist_nonneg
  have hsq : dist (w926984 p N z s) x ^ 2 ≤ (dist (v090231 p N z) ξ + ε') ^ 2 := pow_le_pow_left₀ w579870 w423081 2
  have hcomm : dist ξ (v090231 p N z) = dist (v090231 p N z) ξ := dist_comm _ _
  rw [hcomm] at hs
  nlinarith [sq_nonneg (dist (v090231 p N z) ξ - ε')]

end w883580
