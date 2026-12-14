import P.M61093

noncomputable section
namespace w403962.w180618.w683542
open w439130

section w738162
open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

private def w587913 (k : Type*) [Field k] (n j : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun i => if (i : ℕ) < j then 0 else X i

private theorem w141680 (j : ℕ) :
    (w587913 k n (j + 1)).comp (w587913 k n j) = w587913 k n (j + 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : (i : ℕ) < j
  · simp [w587913, h, lt_asymm h]
  · simp [w587913, h]

private theorem w482614 (j : ℕ) (hj : j < n) :
    RingHom.ker (w587913 k n j) < RingHom.ker (w587913 k n (j + 1)) := by
  refine lt_of_le_of_ne (fun p hp => ?_) (fun h => ?_)
  · rw [RingHom.mem_ker] at hp ⊢
    rw [← w141680, AlgHom.comp_apply, hp, map_zero]
  · have h1 : (X ⟨j, hj⟩ : MvPolynomial (Fin n) k) ∈ RingHom.ker (w587913 k n (j + 1)) := by
      simp [RingHom.mem_ker, w587913]
    rw [← h, RingHom.mem_ker] at h1
    simp [w587913] at h1

private theorem w754370 (hn : 3 ≤ n) (m : Ideal (MvPolynomial (Fin n) k)) [m.IsPrime]
    (hm : RingHom.ker (w587913 k n 3) ≤ m) : 3 ≤ m.height := by
  have : ∀ j, (RingHom.ker (w587913 k n j)).IsPrime := fun j => RingHom.ker_isPrime _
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

private theorem w807348 (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L]
    (hn : 3 ≤ n)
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
    have := Cardinal.toENat.monotone'
      ((Submodule.spanRank_span_le_card (R := MvPolynomial (Fin n) k) _).trans hcard)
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

private theorem w017566 (a b : MvPolynomial (Fin n) k) :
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

private theorem w087031 {p : MvPolynomial (Fin n) k} (hp : p ≠ 0)
    (hu : ¬IsUnit p) :
    0 < p.totalDegree := by
  by_contra h0
  have w918091 : p.totalDegree = 0 := by omega
  obtain ⟨c, hc⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp w918091⟩
  refine hu (isUnit_iff_eq_C_of_isReduced.mpr ⟨c, isUnit_iff_ne_zero.mpr fun hc0 => hp ?_, hc⟩)
  rw [hc, hc0, map_zero]

private theorem w735840 (L : Type*) [Field L] [Algebra k L]
    (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hd : 0 < d) : aeval (0 : Fin n → L) (homogeneousComponent d p) = 0 := by
  rw [MvPolynomial.aeval_zero, constantCoeff_eq, coeff_homogeneousComponent]
  simp [hd.ne]

private theorem w326026 {K : Type*} [Field K] [IsAlgClosed K] {N : ℕ}
    {G : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous N)
    (w523213 : ∀ P : Fin 3 → K, P ≠ 0 → ∃ i, eval P (pderiv i G) ≠ 0) : Irreducible G := by
  have hP : (Pi.single 0 1 : Fin 3 → K) ≠ 0 := fun h => by simpa using congrFun h 0
  have hnc : ∀ r : K, G ≠ C r := by
    rintro r rfl
    obtain ⟨i, hi⟩ := w523213 _ hP
    simp at hi
  have w736210 : G ≠ 0 := by simpa using hnc 0
  have w944467 : G.totalDegree = N := hG.totalDegree w736210
  have w006212 : ¬IsUnit G := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    exact hnc r hr
  refine irreducible_iff.mpr ⟨w006212, fun a b hab => ?_⟩
  by_contra! w713276
  obtain ⟨ha, hb⟩ := w713276
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact w736210 (by simpa using hab)
  have w055743 : b ≠ 0 := by
    rintro rfl
    exact w736210 (by simpa using hab)
  have hAB : G = homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
    have h1 := w017566 a b
    rw [← totalDegree_mul_of_isDomain ha0 w055743, ← hab, w944467,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hG), ite_eq_left rfl] at h1
    exact h1
  obtain ⟨x, hx0, hxA, hxB⟩ := w807348 K le_rfl _ _
    (w735840 K a (w087031 ha0 ha))
    (w735840 K b (w087031 w055743 hb))
  obtain ⟨i, hi⟩ := w523213 x hx0
  apply hi
  rw [hAB, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  rw [show eval x (homogeneousComponent a.totalDegree a) = 0 from hxA,
    show eval x (homogeneousComponent b.totalDegree b) = 0 from hxB]
  ring

end w738162

open D Polynomial

variable {F : Type} [Field F]

private theorem w126144 {L : Type} [Field L] (φ : F →+* L) (u v : F)
    (G : MvPolynomial (Fin 3) F) :
    (w667821 u v G).map (MvPolynomial.map φ) = w667821 (φ u) (φ v) (MvPolynomial.map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w667821]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, MvPolynomial.map_X]
    rw [hp]
    congr 1
    fin_cases i <;> simp [w667821]

private def w809216 {K : Type} [Field K] (u v : K) : (w387038 K)[X] →+* MvPolynomial (Fin 3) K :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1,
      MvPolynomial.X 2 - MvPolynomial.C v * MvPolynomial.X 1]) (MvPolynomial.X 1)

private def w528147 {K : Type} [Field K] (u v : K) : MvPolynomial (Fin 3) K ≃+* (w387038 K)[X] :=
  RingEquiv.ofRingHom (w667821 u v).toRingHom (w809216 u v)
    (by
      refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)) ?_
      · simp [w809216, w667821]
      · fin_cases i <;> simp [w809216, w667821]
      · simp [w809216, w667821])
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [w809216, w667821]
      · fin_cases i <;> simp [w809216, w667821])

theorem w712710 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : v374654 N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
        Irreducible (lift (AlgebraicClosure F) (w043798 G u v)) := by
  have hc' : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G) ≠ 0 :=
    (_root_.map_ne_zero _).mpr hc
  have w495259 : lift (AlgebraicClosure F) (w043798 G u v) =
      Polynomial.C (MvPolynomial.C (algebraMap F (AlgebraicClosure F)
          (MvPolynomial.eval ![u, 1, v] G))⁻¹) *
        w528147 (algebraMap F (AlgebraicClosure F) u) (algebraMap F (AlgebraicClosure F) v)
          (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G) := by
    simp [lift, w043798, w528147, w126144]
  have hu : IsUnit (Polynomial.C (MvPolynomial.C
      (algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G))⁻¹) :
          (w387038 (AlgebraicClosure F))[X]) :=
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc')).map MvPolynomial.C).map Polynomial.C
  rw [w495259, irreducible_isUnit_mul hu, MulEquiv.irreducible_iff]
  exact w326026 (hS.1.map _) hS.2

end w403962.w180618.w683542
