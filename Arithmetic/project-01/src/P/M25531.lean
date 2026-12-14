import P.M56032

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.w550005

theorem w306198 {σ R L : Type*} [CommSemiring R] [CommSemiring L] [Algebra R L]
    {φ : MvPolynomial σ R} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L) (v : σ → L) :
    aeval (fun i => c * v i) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have w795580 : ∑ i ∈ α.support, α i = d := by
    have := hφ (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

variable {k : Type} [Field k]

def w650267 {N : ℕ} (a : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  ∑ i ∈ Finset.range (a.totalDegree + 1), homogeneousComponent i a * X 0 ^ (a.totalDegree - i)

theorem w566088 {N : ℕ} (a : MvPolynomial (Fin (N + 1)) k) :
    (w650267 a).IsHomogeneous a.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ a.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simpa [Nat.add_sub_cancel' hi] using
    (homogeneousComponent_isHomogeneous i a).mul (isHomogeneous_X_pow (R := k) (0 : Fin (N + 1))
        (a.totalDegree - i))

theorem w197166 {L : Type} [CommRing L] [Algebra k L] {N : ℕ} (x : Fin (N + 1) → L) (hx : x
    0 = 1)
    (a : MvPolynomial (Fin (N + 1)) k) : aeval x (w650267 a) = aeval x a := by
  conv_rhs => rw [← sum_homogeneousComponent a]
  simp [w650267, map_sum, hx]

variable {K : Type} [Field K] [Algebra k K]

theorem w127794 (Y : v827334 k K) (z : K) : ∃ (d : ℕ) (F G : MvPolynomial (Fin (Y.M + 1)) k),
    F.IsHomogeneous d ∧ G.IsHomogeneous d ∧ aeval Y.x G ≠ 0 ∧ z * aeval Y.x G = aeval Y.x F := by
  have hz : z ∈ IntermediateField.adjoin k (Set.range Y.x) := by rw [Y.w501751]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hz ⊢
  by_cases hb : aeval Y.x b = 0
  · refine ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, ?_⟩
    simp [hb]
  refine ⟨a.totalDegree + b.totalDegree, w650267 a * X 0 ^ b.totalDegree,
    w650267 b * X 0 ^ a.totalDegree, (w566088 a).mul (isHomogeneous_X_pow _ _),
        ?_, ?_, ?_⟩
  · have h := (w566088 b).mul (isHomogeneous_X_pow (R := k) (0 : Fin (Y.M + 1))
      a.totalDegree)
    rwa [Nat.add_comm b.totalDegree a.totalDegree] at h
  · simpa [w197166 Y.x Y.x_zero, Y.x_zero] using hb
  · simp only [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, mul_one, w197166 Y.x Y.x_zero]
    field_simp

theorem w340495 (Y : v827334 k K) {ι : Type} [Finite ι] (z : ι → K) :
    ∃ (e : ℕ) (B : MvPolynomial (Fin (Y.M + 1)) k) (F : ι → MvPolynomial (Fin (Y.M + 1)) k),
        B.IsHomogeneous e ∧
      (∀ l, (F l).IsHomogeneous (e + 1)) ∧ aeval Y.x B ≠ 0 ∧ ∀ l, z l * aeval Y.x B = aeval Y.x (F
          l) := by
  classical
  have := Fintype.ofFinite ι
  choose d F G hF hG w736210 hz using fun l => w127794 Y (z l)
  refine ⟨∑ l, d l, ∏ l, G l, fun l => X 0 * F l * ∏ l' ∈ Finset.univ.erase l, G l',
    IsHomogeneous.prod _ _ _ fun l _ => hG l, fun l => ?_, ?_, fun l => ?_⟩
  · have h := ((isHomogeneous_X k (0 : Fin (Y.M + 1))).mul (hF l)).mul
      (IsHomogeneous.prod (Finset.univ.erase l) _ _ fun l' _ => hG l')
    convert h using 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun l _ => w736210 l
  · rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← mul_assoc, hz l]
    simp [Y.x_zero, map_prod]

section Transfer

variable {N : ℕ} {ι : Type} (F : ι → MvPolynomial (Fin N) k) (B : MvPolynomial (Fin N) k) (Q :
    MvPolynomial ι k)

def w581584 : MvPolynomial (Fin N) k :=
  ∑ d ∈ Finset.range (Q.totalDegree + 1), aeval F (homogeneousComponent d Q) * B ^ (Q.totalDegree -
      d)

variable {F B}

theorem w325775 {e : ℕ} (hF : ∀ l, (F l).IsHomogeneous e) (hB : B.IsHomogeneous
    e) :
    (w581584 F B Q).IsHomogeneous (e * Q.totalDegree) := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hd : d ≤ Q.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h := ((homogeneousComponent_isHomogeneous d Q).aeval F hF).mul (hB.pow (Q.totalDegree - d))
  rwa [← mul_add, Nat.add_sub_cancel' hd] at h

theorem w311235 {L : Type} [Field L] [Algebra k L] (v : Fin N → L) (w573381 : aeval v B ≠ 0) :
    aeval v (w581584 F B Q) =
      aeval v B ^ Q.totalDegree * aeval (fun l => aeval v (F l) / aeval v B) Q := by
  have key : ∀ d ∈ Finset.range (Q.totalDegree + 1), aeval v (aeval F (homogeneousComponent d Q) *
      B ^ (Q.totalDegree - d)) = aeval v B ^ Q.totalDegree *
        aeval (fun l => aeval v (F l) / aeval v B) (homogeneousComponent d Q) := by
    intro d hd
    have hd : d ≤ Q.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have h1 : aeval v (aeval F (homogeneousComponent d Q)) =
        aeval (fun l => aeval v (F l)) (homogeneousComponent d Q) := by
      rw [← AlgHom.comp_apply, comp_aeval]
    have h2 : (fun l => aeval v (F l)) = fun l => aeval v B * (aeval v (F l) / aeval v B) := by
      funext l; field_simp
    rw [map_mul, h1, h2, w306198 (homogeneousComponent_isHomogeneous d Q),
        map_pow,
      ← Nat.add_sub_cancel' hd, pow_add, Nat.add_sub_cancel_left]
    ring
  rw [w581584, map_sum, Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum,
      sum_homogeneousComponent]

theorem w571283 [Algebra k ℂ] {e : ℕ} (hF : ∀ l, (F l).IsHomogeneous e) (hB : B.IsHomogeneous
    e)
    {x : Fin N → K} {S : Set (v506607 N)} (hS : w911593 (k := k) x S) {y : v506607 N} (hy : y ∈ S)
    (w434634 : aeval x B ≠ 0) (w349350 : aeval y B ≠ 0) (hQ : aeval (fun l => aeval x (F l) / aeval x B) Q =
        0) :
    aeval (fun l => aeval y (F l) / aeval y B) Q = 0 := by
  have h0 : aeval x (w581584 F B Q) = 0 := by rw [w311235 Q x w434634, hQ, mul_zero]
  have h1 := ((hS y).1 hy).2 _ _ (w325775 Q hF hB) h0
  rw [w311235 Q y w349350] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ w349350)

end Transfer

end w439130.w772194.w550005
