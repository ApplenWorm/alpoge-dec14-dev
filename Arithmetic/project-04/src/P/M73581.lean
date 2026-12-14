module
public import P.M18960

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma w635074 (hs : w464293 L L' s) {t : ℂ} (ht : t ∈ s) :
    ∃ u ∈ s, -t - u ∈ L.lattice := by
  rcases hs.2.2.2 (-t) (neg_mem (hs.2.1 t ht).1) with h | h
  · exact absurd (by simpa using neg_mem h) (hs.2.1 t ht).2
  · exact h

private lemma w833559 {t u : ℂ} (h : -t - u ∈ L.lattice) :
    L.weierstrassP u = L.weierstrassP t ∧ L.derivWeierstrassP u = -L.derivWeierstrassP t := by
  have e : u = -t - (-t - u) := by ring
  constructor
  · calc L.weierstrassP u = L.weierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.weierstrassP (-t) := L.weierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = L.weierstrassP t := L.weierstrassP_neg t
  · calc L.derivWeierstrassP u = L.derivWeierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.derivWeierstrassP (-t) := L.derivWeierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = -L.derivWeierstrassP t := L.derivWeierstrassP_neg t

private lemma w803557 (hs : w464293 L L' s) (x : ℂ) :
    ∑ t ∈ s, L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2) = 0 := by
  have hodd : ∀ t u : ℂ, -t - u ∈ L.lattice →
      L.derivWeierstrassP u / (2 * (x - L.weierstrassP u) ^ 2) =
        -(L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2)) := by
    intro t u h
    obtain ⟨h₁, h₂⟩ := w833559 h
    rw [h₁, h₂, neg_div]
  refine Finset.sum_involution (fun t ht ↦ (w635074 hs ht).choose) ?_ ?_ ?_ ?_
  · intro t ht
    rw [hodd t _ (w635074 hs ht).choose_spec.2, add_neg_cancel]
  · intro t ht w713276 heq
    have h := hodd t _ (w635074 hs ht).choose_spec.2
    rw [heq] at h
    exact w713276 (by linear_combination h / 2)
  · intro t ht
    exact (w635074 hs ht).choose_spec.1
  · intro t ht
    have hu := (w635074 hs ht).choose_spec
    have w573381 := (w635074 hs hu.1).choose_spec
    refine hs.2.2.1 _ w573381.1 t ht ?_
    have e : (w635074 hs hu.1).choose - t =
        (-(w635074 hs ht).choose - t) -
          (-(w635074 hs ht).choose - (w635074 hs hu.1).choose) := by
      ring
    rw [e]
    refine L.lattice.sub_mem ?_ w573381.2
    convert hu.2 using 1
    ring

theorem w471285 (hs : w464293 L L' s)
    {z : ℂ} (hz : z ∉ L.lattice) (w713276 : ∀ t ∈ s, L.weierstrassP z ≠ L.weierstrassP t) :
    L'.weierstrassP z = w793944 L.weierstrassP
      (fun t ↦ (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2)
      (fun t ↦ (12 * L.weierstrassP t ^ 2 - L.g₂) / 4) s (L.weierstrassP z) := by
  have w220495 : ∀ t ∈ s, L.weierstrassP (z - t) - L.weierstrassP t =
      ((4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2 /
          (L.weierstrassP z - L.weierstrassP t) ^ 2 +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / 4 / (L.weierstrassP z - L.weierstrassP t)) +
      L.derivWeierstrassP z *
        (L.derivWeierstrassP t / (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2)) := by
    intro t ht
    have h := sub_ne_zero.mpr (w713276 t ht)
    rw [w232199 L hz (hs.2.1 t ht).2 (w713276 t ht)]
    field_simp
  rw [w164766 hs, w793944, Finset.sum_congr rfl w220495, Finset.sum_add_distrib,
    ← Finset.mul_sum, w803557 hs, mul_zero, add_zero]

end w387988.v622112
