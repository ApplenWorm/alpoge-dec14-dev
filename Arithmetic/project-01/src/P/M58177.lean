module
public import P.M93135
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open Polynomial w439130.V.w618655

variable {τ : Type}

private theorem w586498 {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 τ τ g g' P 0).1 h hP

private theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial τ ℤ) :=
  (w951798 τ τ g g 0 0).2.1

private theorem w996726 {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : v992012 g P)
    (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) :=
  (w951798 τ τ g g P Q).2.2.2.2.2.1 hP hQ

private theorem w248387 {g g' : ℕ} {P Q : MvPolynomial τ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 τ τ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w152554 {B : ℕ} {p : Polynomial (MvPolynomial τ ℤ)}
    (h : ∀ k, v992012 B (p.coeff k)) (k : ℕ) : v992012 B ((X * p).coeff k) := by
  cases k with
  | zero => simpa using w231464 B
  | succ k => simpa [coeff_X_mul] using h k

private theorem w989663 {B : ℕ} {t : MvPolynomial τ ℤ} (h : v992012 B t) (k : ℕ) :
    v992012 B ((C t : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
  rw [coeff_C]
  split_ifs
  exacts [h, w231464 B]

private theorem w619479 {g : ℕ} (ν : Polynomial (MvPolynomial τ ℤ))
    (hν : ∀ k, v992012 g (ν.coeff k)) (hn : 0 < ν.natDegree) (j : ℕ) :
    ∃ q r : Polynomial (MvPolynomial τ ℤ), C ν.leadingCoeff ^ j * X ^ j = q * ν + r ∧
      r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      ∀ k, v992012 (j * (g + 1)) (q.coeff k) ∧ v992012 (j * (g + 1)) (r.coeff k) := by
  induction j with
  | zero =>
    refine ⟨0, 1, by simp, by simpa using hn, by simp, fun k => ⟨by simpa using w231464 0, ?_⟩⟩
    simpa using w989663 ((w951798 τ τ 0 0 0 0).2.2.2.1 1 (by simp)) k
  | succ j ih =>
    obtain ⟨q, r, hqr, hr, hq, hB⟩ := ih
    set a := ν.leadingCoeff
    set n := ν.natDegree
    set t := r.coeff (n - 1)
    have ha : v992012 g a := hν n
    refine ⟨C a * (X * q) + C t, C a * (X * r) - C t * ν, ?_, ?_, ?_, fun k => ?_⟩
    · linear_combination C a * X * hqr
    · have top : ∀ k, n ≤ k → (C a * (X * r) - C t * ν).coeff k = 0 := by
        intro k hk
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul]
        rcases hk.eq_or_lt with h | h
        · rw [show k = n - 1 by omega, Nat.sub_add_cancel hn]
          change a * t - t * a = 0
          ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
            coeff_eq_zero_of_natDegree_lt h]
          ring
      have := natDegree_le_iff_coeff_eq_zero.2 fun k (hk : n - 1 < k) => top k (by omega)
      omega
    · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_le (R := MvPolynomial τ ℤ)
      omega
    · have hj : g + j * (g + 1) + 1 = (j + 1) * (g + 1) := by ring
      rw [← hj, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, sub_eq_add_neg]
      refine ⟨w996726 (w248387 ha (w152554                     (fun k => (hB k).1) k))
        (w586498 (by omega) (w989663 (hB (n - 1)).2            k)),
        w996726 (w248387 ha (w152554 (fun k                    => (hB k).2) k)) ?_⟩
      exact (w951798 τ τ _ 0 _ 0).2.2.2.2.1
        (w586498 (by omega) (w248387 (hB (n - 1)).2 (hν        k)))

theorem w965733 : w883086 := by
  intro τ g e j ν hν hn w862095
  have ha : v992012 g ν.leadingCoeff := hν.2 _
  have w462571 := (w951798 τ τ g 0 ν.leadingCoeff 0).2.2.2.2.2.2.2.1 ha
  by_cases hj : j < ν.natDegree
  · refine ⟨0, C ν.leadingCoeff ^ e * X ^ j, by simp, ?_, by simp,
      fun k => ⟨by simpa using w231464 _, ?_⟩, fun _ => rfl⟩
    · rw [← C_pow]
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hj
    · rw [← C_pow, coeff_C_mul_X_pow]
      split_ifs
      exacts [w586498 (by nlinarith) (w462571 e), w231464 _]
  obtain ⟨q, r, hqr, hr, hq, hB⟩ := w619479 ν hν.2 hn j
  have hs : (e - j) * g + j * (g + 1) ≤ e * (g + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le w862095
    rw [Nat.add_sub_cancel_left]
    nlinarith
  refine ⟨C (ν.leadingCoeff ^ (e - j)) * q, C (ν.leadingCoeff ^ (e - j)) * r, ?_,
    (natDegree_C_mul_le _ _).trans_lt hr, (natDegree_C_mul_le _ _).trans hq, fun k => ?_,
    fun h => absurd h hj⟩
  · rw [← pow_sub_mul_pow _ w862095, mul_assoc, hqr, C_pow]
    ring
  · simp only [coeff_C_mul]
    exact ⟨w586498 hs (w248387 (w462571 _) (hB k).1),
      w586498 hs (w248387 (w462571 _) (hB k).2)⟩

end w439130.w250134.w618655
