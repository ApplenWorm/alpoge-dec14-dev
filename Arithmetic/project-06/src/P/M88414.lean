module
public import Mathlib
public import P.M60333

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open MvPolynomial

namespace w738162

variable {k : Type*} [Field k] {n : ℕ}

def w587913 (k : Type*) [Field k] (n j : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun i => if (i : ℕ) < j then 0 else X i

theorem w141680 (j : ℕ) :
    (w587913 k n (j + 1)).comp (w587913 k n j) = w587913 k n (j + 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : (i : ℕ) < j
  · simp [w587913, h, lt_asymm h]
  · simp [w587913, h]

instance w365704 (j : ℕ) : (RingHom.ker (w587913 k n j)).IsPrime :=
  RingHom.ker_isPrime _

theorem w482614 (j : ℕ) (hj : j < n) :
    RingHom.ker (w587913 k n j) < RingHom.ker (w587913 k n (j + 1)) := by
  refine lt_of_le_of_ne (fun p hp => ?_) (fun h => ?_)
  · rw [RingHom.mem_ker] at hp ⊢
    rw [← w141680, AlgHom.comp_apply, hp, map_zero]
  · have h1 : (X ⟨j, hj⟩ : MvPolynomial (Fin n) k) ∈ RingHom.ker (w587913 k n (j + 1)) := by
      simp [RingHom.mem_ker, w587913]
    rw [← h, RingHom.mem_ker] at h1
    simp [w587913] at h1

theorem w754370 (hn : 3 ≤ n) (m : Ideal (MvPolynomial (Fin n) k)) [m.IsPrime]
    (hm : RingHom.ker (w587913 k n 3) ≤ m) : 3 ≤ m.height := by
  have w254759 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (w482614 (k := k) (n := n) 0 (by omega)))
  have h12 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (w482614 (k := k) (n := n) 1 (by omega)))
  have h23 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (w482614 (k := k) (n := n) 2 (by omega)))
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (RingHom.ker (w587913 k        n 0)).height + 1 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ (RingHom.ker (w587913 k        n 1)).height + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (w587913 k        n 2)).height + 1 := by gcongr
    _ ≤ (RingHom.ker (w587913 k        n 3)).height := h23
    _ ≤ m.height := Ideal.height_mono hm

theorem w807348 (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] (hn : 3 ≤ n)
    (A B : MvPolynomial (Fin n) k) (hA : aeval (0 : Fin n → L) A = 0)
    (hB : aeval (0 : Fin n → L) B = 0) :
    ∃ x : Fin n → L, x ≠ 0 ∧ aeval x A = 0 ∧ aeval x B = 0 := by
  by_contra! h
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {A, B}
  let m : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (aeval (R := k) (0 : Fin n → L))
  have hmp : m.IsPrime := RingHom.ker_isPrime _
  have hIm : I ≤ m := by
    rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · exact hA
    · exact hB
  have w062432 : I.radical = m := by
    apply le_antisymm
    · exact (Ideal.radical_mono hIm).trans hmp.radical.le
    · rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
      intro p hp
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [mem_zeroLocus_iff] at hx
      have hxA := hx A (Ideal.subset_span (by simp))
      have hxB := hx B (Ideal.subset_span (by simp))
      by_cases hx0 : x = 0
      · subst hx0
        exact hp
      · exact absurd hxB (h x hx0 hxA)
  have w159613 : m ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, w062432, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hle := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I m w159613
  have hcard : Cardinal.mk ({A, B} : Set (MvPolynomial (Fin n) k)) ≤ 2 :=
    Cardinal.mk_insert_le.trans (by rw [Cardinal.mk_singleton]; norm_num)
  have w477261 : Cardinal.toENat (Submodule.spanRank I) ≤ 2 := by
    have := Cardinal.toENat.monotone' ((Submodule.spanRank_span_le_card (R := MvPolynomial (Fin n) k) _).trans hcard)
    simpa using this
  have h3 : 3 ≤ m.height := w754370 hn m fun p hp => by
    rw [RingHom.mem_ker] at hp ⊢
    have hcomp : (aeval (R := k) (0 : Fin n → L)).comp (w587913 k n 3) = aeval 0 := by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi : (i : ℕ) < 3 <;> simp [w587913, hi]
    rw [← hcomp, AlgHom.comp_apply, hp, map_zero]
  have := h3.trans (hle.trans w477261)
  norm_num at this

theorem w017566 (a b : MvPolynomial (Fin n) k) :
    homogeneousComponent (a.totalDegree + b.totalDegree) (a * b) =
      homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
  have w220495 : ∀ i j, homogeneousComponent (a.totalDegree + b.totalDegree)
      (homogeneousComponent i a * homogeneousComponent j b) =
        if a.totalDegree + b.totalDegree = i + j then
          homogeneousComponent i a * homogeneousComponent j b else 0 := fun i j =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      ((homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j b)))
  rw [show a * b = ∑ i ∈ Finset.range (a.totalDegree + 1), ∑ j ∈ Finset.range (b.totalDegree + 1),
      homogeneousComponent i a * homogeneousComponent j b by
    rw [← Finset.sum_mul_sum, sum_homogeneousComponent, sum_homogeneousComponent]]
  simp_rw [map_sum, w220495]
  rw [Finset.sum_eq_single a.totalDegree]
  · rw [Finset.sum_eq_single b.totalDegree]
    · simp
    · intro j hj w713276
      rw [Finset.mem_range] at hj
      exact ite_eq_right_iff.mpr fun _ => by omega
    · intro hj
      simp at hj
  · intro i hi w713276
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact ite_eq_right_iff.mpr fun _ => by omega
  · intro hi
    simp at hi

theorem w087031 {p : MvPolynomial (Fin n) k} (hp : p ≠ 0) (hu : ¬IsUnit p) :
    0 < p.totalDegree := by
  by_contra h0
  have w918091 : p.totalDegree = 0 := by omega
  obtain ⟨c, hc⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp w918091⟩
  refine hu (isUnit_iff_eq_C_of_isReduced.mpr ⟨c, isUnit_iff_ne_zero.mpr fun hc0 => hp ?_, hc⟩)
  rw [hc, hc0, map_zero]

theorem w735840 (L : Type*) [Field L] [Algebra k L] (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hd : 0 < d) : aeval (0 : Fin n → L) (homogeneousComponent d p) = 0 := by
  rw [MvPolynomial.aeval_zero, constantCoeff_eq, coeff_homogeneousComponent]
  simp [hd.ne]

end w738162

open w738162

theorem w226195 : w794233 := by
  intro K _ _ n N F hn hN hF w523213
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h0 := w523213 (Pi.single ⟨0, by omega⟩ 1) (fun i => by simp)
    simpa using congrFun h0 ⟨0, by omega⟩
  have w591794 : F.totalDegree = N := hF.totalDegree hF0
  have w105191 : ¬IsUnit F := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    rw [hr, totalDegree_C] at w591794
    omega
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_iff.mpr ⟨w105191, fun a b hab => ?_⟩)
  by_contra! w713276
  obtain ⟨ha, hb⟩ := w713276
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hF0 (by simpa using hab)
  have w055743 : b ≠ 0 := by
    rintro rfl
    exact hF0 (by simpa using hab)
  have hAB : F = homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
    have h1 := w017566 a b
    rw [← totalDegree_mul_of_isDomain ha0 w055743, ← hab, w591794,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hF), ite_eq_left rfl] at h1
    exact h1
  obtain ⟨x, hx0, hxA, hxB⟩ := w807348 (AlgebraicClosure K) hn _ _
    (w735840 _ a (w087031 ha0 ha))
    (w735840 _ b (w087031 w055743 hb))
  refine hx0 (w523213 x fun i => ?_)
  rw [hAB, Derivation.leibniz]
  simp [hxA, hxB]

end w439130.V.w874488
