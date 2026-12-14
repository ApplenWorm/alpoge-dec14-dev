module
public import P.M32676

@[expose] public section

noncomputable section

namespace w387988.w897473

namespace w796320

open Polynomial

variable {R : Type} [CommRing R]

private theorem w748335 (s Q : PowerSeries R) {n c : ℕ} (hc : c < n) :
    ∑ b : Fin n, PowerSeries.coeff (b : ℕ) s * PowerSeries.coeff c (PowerSeries.X ^ (b : ℕ) * Q) =
      PowerSeries.coeff c (s * Q) := by
  have hsub : Finset.range (c + 1) ⊆ Finset.range n := Finset.range_subset_range.mpr hc
  calc ∑ b : Fin n, PowerSeries.coeff (b : ℕ) s * PowerSeries.coeff c (PowerSeries.X ^ (b : ℕ) * Q)
      = ∑ b ∈ Finset.range n, PowerSeries.coeff b s * PowerSeries.coeff c (PowerSeries.X ^ b * Q) :=
        Fin.sum_univ_eq_sum_range
          (fun b => PowerSeries.coeff b s * PowerSeries.coeff c (PowerSeries.X ^ b * Q)) n
    _ = ∑ b ∈ Finset.range (c + 1),
          PowerSeries.coeff b s * PowerSeries.coeff c (PowerSeries.X ^ b * Q) := by
        refine (Finset.sum_subset hsub fun b _ hb => ?_).symm
        simp only [Finset.mem_range] at hb
        simp [PowerSeries.coeff_X_pow_mul', show ¬ b ≤ c by omega]
    _ = ∑ b ∈ Finset.range (c + 1), PowerSeries.coeff b s * PowerSeries.coeff (c - b) Q := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp [PowerSeries.coeff_X_pow_mul', Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)]
    _ = PowerSeries.coeff c (s * Q) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem w742145 (Q : PowerSeries R) (hQ : PowerSeries.coeff 0 Q = 1) (n : ℕ) :
    (Matrix.of fun b c : Fin n =>
      PowerSeries.coeff (c : ℕ) (PowerSeries.X ^ (b : ℕ) * Q)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun b _ => ?_
    simp [PowerSeries.coeff_X_pow_mul', hQ]
  · intro b c hcb
    have h : c < b := hcb
    simp [PowerSeries.coeff_X_pow_mul', not_le.mpr h]

private theorem w810635 (D : ℕ) (f : PowerSeries R) (P Q : R[X]) (hQ : Q.coeff 0 = 1)
    (hPQ : ∀ n < 2 * D, PowerSeries.coeff n ((Q : PowerSeries R) * f) = P.coeff n) :
    let M : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) R := Matrix.of fun r c =>
      (Sum.elim (fun i : Fin D => X ^ (i : ℕ) * Q) (fun i : Fin D => X ^ (i : ℕ) * P) r).coeff
        (Sum.elim (fun j : Fin D => (j : ℕ)) (fun j : Fin D => D + (j : ℕ)) c)
    (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f).det = M.det ∨
      (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f).det = -M.det := by
  intro M
  let e : Fin D ⊕ Fin D ≃ Fin (D + D) := finSumFinEquiv
  have hidx : ∀ k : Fin D ⊕ Fin D,
      Sum.elim (fun j : Fin D => (j : ℕ)) (fun j : Fin D => D + (j : ℕ)) k = (e k : ℕ) := by
    rintro (k | k) <;> simp [e, Nat.add_comm]
  let s : Fin D ⊕ Fin D → PowerSeries R :=
    Sum.elim (fun i : Fin D => PowerSeries.X ^ (i : ℕ))
      (fun i : Fin D => PowerSeries.X ^ (i : ℕ) * f)
  let N : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) R :=
    Matrix.of fun r k => PowerSeries.coeff (e k : ℕ) (s r)
  let T : Matrix (Fin (D + D)) (Fin (D + D)) R :=
    Matrix.of fun b c => PowerSeries.coeff (c : ℕ) (PowerSeries.X ^ (b : ℕ) * (Q : PowerSeries R))
  let B : Matrix (Fin D) (Fin D) R :=
    Matrix.of fun i j => PowerSeries.coeff (D + (j : ℕ)) (PowerSeries.X ^ (i : ℕ) * f)
  have hM : M = N * T.submatrix e e := by
    ext r c
    simp only [M, N, T, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, hidx]
    rw [Fintype.sum_equiv e _ (fun b : Fin (D + D) =>
      PowerSeries.coeff (b : ℕ) (s r) *
        PowerSeries.coeff (e c : ℕ) (PowerSeries.X ^ (b : ℕ) * (Q : PowerSeries R)))
      (fun _ => rfl), w748335 _ _ (e c).isLt]
    rcases r with i | i
    · simp [s, ← Polynomial.coeff_coe]
    · have hc := (e c).isLt
      simp only [Sum.elim_inr, s, Polynomial.coeff_X_pow_mul']
      rw [show PowerSeries.X ^ (i : ℕ) * f * (Q : PowerSeries R) =
          PowerSeries.X ^ (i : ℕ) * ((Q : PowerSeries R) * f) by ring,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with h
      · exact (hPQ _ (by omega)).symm
      · rfl
  have hN : N = Matrix.fromBlocks 1 0
      (Matrix.of fun i j : Fin D => PowerSeries.coeff (j : ℕ) (PowerSeries.X ^ (i : ℕ) * f)) B := by
    ext (i | i) (j | j)
    · simp [N, s, e, Matrix.one_apply, PowerSeries.coeff_X_pow, Fin.ext_iff, eq_comm]
    · simp [N, s, e, PowerSeries.coeff_X_pow]
      omega
    · simp [N, s, e]
    · simp [N, s, e, B, Nat.add_comm]
  have hH : (Matrix.of fun i j : Fin D => PowerSeries.coeff ((i : ℕ) + j + 1) f) =
      B.submatrix Fin.revPerm id := by
    ext i j
    have hi := i.isLt
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, Fin.revPerm_apply, B,
      PowerSeries.coeff_X_pow_mul', Fin.val_rev]
    split_ifs with h
    · exact congrArg (fun n => PowerSeries.coeff n f) (by omega)
    · omega
  have w584815 : M.det = B.det := by
    rw [hM, Matrix.det_mul, Matrix.det_submatrix_equiv_self, w742145 _ (by simpa using hQ), hN,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_one]
  rw [hH, Matrix.det_permute, w584815]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin D))) with h | h
  · left
    simp [h]
  · right
    simp [h]

variable [Algebra ℚ R]

private theorem w279805 {M : Type} {L : ℕ} (S : v100803 R M L) (n l : ℕ) (ρ : ℝ)
    (p : R[X])
    (hp : ∀ m < n, p.coeff m ∈ S.V 0 ρ l) (i c : ℕ) (hc : c < n) :
    (X ^ i * p).coeff c ∈ S.V 0 ρ l := by
  rw [mul_comm, Polynomial.coeff_mul_X_pow']
  split_ifs with h
  · exact hp (c - i) (by omega)
  · exact S.zero_mem _ _ _

private theorem w835024 (w079452 : w759989) {M : Type} {L : ℕ} (S : v100803 R M L) (D l : ℕ) (ρ : ℝ)
    (P Q : R[X]) (hP : ∀ m < 2 * D, P.coeff m ∈ S.V 0 ρ l)
    (hQ : ∀ m < 2 * D, Q.coeff m ∈ S.V 0 ρ l) :
    (Matrix.of fun r c : Fin D ⊕ Fin D =>
      (Sum.elim (fun i : Fin D => X ^ (i : ℕ) * Q) (fun i : Fin D => X ^ (i : ℕ) * P) r).coeff
        (Sum.elim (fun j : Fin D => (j : ℕ)) (fun j : Fin D => D + (j : ℕ)) c)).det ∈
      S.V 0 (2 * D * ρ) (2 * D * (l + 2 * D)) := by
  have hmem := (w079452 R M L S).2.2 (Fin D ⊕ Fin D) (Matrix.of fun r c : Fin D ⊕ Fin D =>
      (Sum.elim (fun i : Fin D => X ^ (i : ℕ) * Q) (fun i : Fin D => X ^ (i : ℕ) * P) r).coeff
        (Sum.elim (fun j : Fin D => (j : ℕ)) (fun j : Fin D => D + (j : ℕ)) c))
    0 0 (fun _ => ρ) 0 l (by
      rintro (i | i) (j | j) <;>
        simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
      · exact w279805 S (2 * D) l ρ Q hQ i j (by omega)
      · exact w279805 S (2 * D) l ρ Q hQ i (D + j) (by omega)
      · exact w279805 S (2 * D) l ρ P hP i j (by omega)
      · exact w279805 S (2 * D) l ρ P hP i (D + j) (by omega))
  have hw : ∑ i : Fin D ⊕ Fin D,
      ((0 : Fin D ⊕ Fin D → M → ℤ) i + (0 : Fin D ⊕ Fin D → M → ℤ) i) = 0 := by
    simp
  have hc : ∑ i : Fin D ⊕ Fin D, ((fun _ => ρ) i + (0 : Fin D ⊕ Fin D → ℝ) i) = 2 * D * ρ := by
    simp only [Pi.zero_apply, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hl : Fintype.card (Fin D ⊕ Fin D) * (l + Fintype.card (Fin D ⊕ Fin D)) =
      2 * D * (l + 2 * D) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring
  rwa [hw, hc, hl] at hmem

end w796320

open w796320 in
theorem w592211 : w796320 := by
  intro w079452 R M _ _ L S D l ρ f P Q w307765 hdvd hPQ
  have w734129 : ∀ n < 2 * D, PowerSeries.coeff n
      ((PowerSeries.trunc (2 * D + 1) Q : PowerSeries R) * f) =
        (PowerSeries.trunc (2 * D) P).coeff n := by
    intro n hn
    have h1 : PowerSeries.coeff n (Q * f - P) = 0 := PowerSeries.X_pow_dvd_iff.mp hdvd n hn
    rw [map_sub, sub_eq_zero] at h1
    rw [PowerSeries.coeff_trunc, ← h1, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [hn, ite_true]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hlt : x.1 < 2 * D + 1 := by omega
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hlt]
  have w146387 : (PowerSeries.trunc (2 * D + 1) Q).coeff 0 = 1 := by
    simp [PowerSeries.coeff_trunc, w307765]
  have hmem := w835024 w079452 S D l ρ (PowerSeries.trunc (2 * D) P) (PowerSeries.trunc (2 * D + 1) Q)
    (fun m hm => by simpa [PowerSeries.coeff_trunc, hm] using (hPQ m hm).1)
    (fun m hm => by
      simpa [PowerSeries.coeff_trunc, show m < 2 * D + 1 by omega] using (hPQ m hm).2)
  have key := w810635 D f _ _ w146387 w734129
  dsimp only at key
  rcases key with h | h
  · rw [w167561, h]
    exact hmem
  · rw [w167561, h]
    exact S.neg_mem _ _ _ _ hmem

end w387988.w897473
