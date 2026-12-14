import P.M83199

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w874488

theorem w465852 {L K : Type} [Field L] [Field K] [Algebra L K] {δ : ℕ}
    {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ) (c : K) (X : Fin 3 → K) :
    aeval (fun i => c * X i) G = c ^ δ * aeval X G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : m.degree = δ := by
    rw [Finsupp.degree_eq_weight_one]; exact hG (mem_support_iff.mp hm)
  have w237745 : ∑ i ∈ m.support, m i = δ := by rw [← w795580]; rfl
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [w237745]
  ring

private def w078688 {L K : Type} [Field L] [Field K] [Algebra L K] (X : Fin 3 → K) (N : ℕ) (z : K) : Prop :=
  ∃ H : MvPolynomial (Fin 3) L, H.IsHomogeneous N ∧ z = aeval X H

private lemma w129577 {L K : Type} [Field L] [Field K] [Algebra L K] {X : Fin 3 → K} {N : ℕ} {z : K}
    (h : w078688 (L := L) X N z) (i : Fin 3) (e : ℕ) : w078688 (L := L) X (N + e) (z * X i ^ e) := by
  obtain ⟨H, hH, rfl⟩ := h
  exact ⟨H * MvPolynomial.X i ^ e, hH.mul (isHomogeneous_X_pow i e), by simp⟩

private lemma w788052 {L K : Type} [Field L] [Field K] [Algebra L K] {X : Fin 3 → K} {N : ℕ} {z w : K}
    (hz : w078688 (L := L) X N z) (hw : w078688 (L := L) X N w) : w078688 (L := L) X N (z + w) := by
  obtain ⟨H, hH, rfl⟩ := hz
  obtain ⟨H', w837062, rfl⟩ := hw
  exact ⟨H + H', hH.add w837062, by simp⟩

private lemma w854568 {L K : Type} [Field L] [Field K] [Algebra L K] {X : Fin 3 → K} {N : ℕ} {z : K}
    (hz : w078688 (L := L) X N z) (r : L) : w078688 (L := L) X N (algebraMap L K r * z) := by
  obtain ⟨H, hH, rfl⟩ := hz
  refine ⟨C r * H, ?_, by simp⟩
  simpa using (isHomogeneous_C (Fin 3) r).mul hH

theorem v504438 {L K : Type} [Field L] [Field K] [Algebra L K] (X : Fin 3 → K) (k : Fin 3)
    (hk : X k ≠ 0) (y : K) :
    y ∈ Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹) ↔
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X k ^ n = aeval X H := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨1, MvPolynomial.X i, isHomogeneous_X L i, by field_simp; simp⟩
    | algebraMap r => exact ⟨0, C r, isHomogeneous_C (Fin 3) r, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨n, H, hH, hx⟩ := hx
      obtain ⟨m, H', w837062, hz⟩ := hz
      refine ⟨n + m, H * MvPolynomial.X k ^ m + H' * MvPolynomial.X k ^ n,
        (hH.mul (isHomogeneous_X_pow k m)).add ?_, ?_⟩
      · rw [add_comm n m]; exact w837062.mul (isHomogeneous_X_pow k n)
      · simp only [map_add, map_mul, map_pow, aeval_X, ← hx, ← hz]; ring
    | mul x z _ _ hx hz =>
      obtain ⟨n, H, hH, hx⟩ := hx
      obtain ⟨m, H', w837062, hz⟩ := hz
      exact ⟨n + m, H * H', hH.mul w837062, by simp only [map_mul, ← hx, ← hz]; ring⟩
  · rintro ⟨n, H, hH, hy⟩
    have w107972 : aeval (fun i => (X k)⁻¹ * X i) H = y := by
      rw [w465852 hH, ← hy, inv_pow, mul_comm y, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hk), one_mul]
    have hf : (fun i => X i * (X k)⁻¹) = fun i => (X k)⁻¹ * X i := funext fun i => mul_comm _ _
    rw [← w107972, Algebra.adjoin_range_eq_range_aeval, hf]
    exact ⟨H, rfl⟩

theorem v063466 {L : Type} [Field L] (X : Fin 3 → L⸨X⸩) (y : L⸨X⸩) (h0 : (X 0).coeff 0 = 0)
    (h1 : (X 1).coeff 0 = 1) (h2 : (X 2).coeff 0 = 0) : v024771 X y ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨n, H, hH, he⟩ := h (Pi.single 0 1) (by simp [Fin.sum_univ_three, h0])
      exact ⟨n, H, hH, by simpa [Fin.sum_univ_three] using he⟩
    · obtain ⟨n, H, hH, he⟩ := h (Pi.single 2 1) (by simp [Fin.sum_univ_three, h2])
      exact ⟨n, H, hH, by simpa [Fin.sum_univ_three] using he⟩
  · rintro ⟨⟨n, H, hH, hn⟩, ⟨m, H', w837062, hm⟩⟩ l hl
    have w239942 : l 1 = 0 := by simpa [Fin.sum_univ_three, h0, h1, h2] using hl
    have hs : ∀ (r : L) (x : L⸨X⸩), r • x = algebraMap L L⸨X⸩ r * x := fun r x => by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    have hsum : ∑ i, l i • X i = algebraMap L L⸨X⸩ (l 0) * X 0 + algebraMap L L⸨X⸩ (l 2) * X 2 := by
      simp [Fin.sum_univ_three, w239942, hs]
    have w220495 : ∀ j ∈ Finset.range (n + m + 1),
        w078688 (L := L) X (n + m) (y * (X 0 ^ j * X 2 ^ (n + m - j))) := by
      intro j hj
      have hj : j ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hnj : n ≤ j
      · have h' := w129577 (w129577 (L := L) ⟨H, hH, hn⟩ 0 (j - n)) 2 (n + m - j)
        have e : n + (j - n) + (n + m - j) = n + m := by omega
        rw [e] at h'
        convert h' using 1
        rw [show X 0 ^ j = X 0 ^ n * X 0 ^ (j - n) by rw [← pow_add]; congr 1; omega]; ring
      · have h' := w129577 (w129577 (L := L) ⟨H', w837062, hm⟩ 0 j) 2 (n + m - j - m)
        have e : m + j + (n + m - j - m) = n + m := by omega
        rw [e] at h'
        convert h' using 1
        rw [show X 2 ^ (n + m - j) = X 2 ^ m * X 2 ^ (n + m - j - m) by rw [← pow_add]; congr 1; omega]
        ring
    have key : w078688 (L := L) X (n + m) (y * (∑ i, l i • X i) ^ (n + m)) := by
      rw [hsum, add_pow, Finset.mul_sum]
      refine Finset.sum_induction _ (w078688 (L := L) X (n + m)) (fun a b ha hb => w788052 ha hb)
        ⟨0, isHomogeneous_zero _ _ _, by simp⟩ fun j hj => ?_
      have e : y * ((algebraMap L L⸨X⸩ (l 0) * X 0) ^ j * (algebraMap L L⸨X⸩ (l 2) * X 2) ^ (n + m - j) *
          ((n + m).choose j : L⸨X⸩)) = algebraMap L L⸨X⸩ (l 0 ^ j * l 2 ^ (n + m - j) * ((n + m).choose j : L)) *
            (y * (X 0 ^ j * X 2 ^ (n + m - j))) := by
        simp only [map_mul, map_pow, map_natCast]; ring
      rw [e]
      exact w854568 (w220495 j hj) _
    obtain ⟨H'', w919122, he⟩ := key
    exact ⟨n + m, H'', w919122, he⟩

end w439130.w705092.w151119.w874488
