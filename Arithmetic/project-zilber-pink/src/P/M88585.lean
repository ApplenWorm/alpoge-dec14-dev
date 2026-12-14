module
public import P.M54562
public import P.M54162
import P.M86432

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace w357961.w645948
open v747052 v747052.Sub w904492 v746865
variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k)

abbrev w995356 (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := w271316 1 0 e

theorem w907311 (e : ℕ) : w837720 ℚ (w995356 e) = w271316 1 0 e := by
  ext
  simp [w837720, w995356, w271316, apply_ite]

theorem w694339 (e : ℕ) : w051120 ℤ (Fin.succ : Fin e → Fin (e + 1)) * w995356 e = 1 := by
  ext
  simp [w079189, w995356, w271316, Matrix.one_apply, Fin.ext_iff]

theorem w938356 (h₀ : E.w932892 (0, 1)) (e : ℕ) :
    v569334 (ev 0 (e + 1)) (E.w915440 (e + 1)) = w373349 (w995356 e) (E.w915440 e) := by
  have hoff : E.w932892 (0, -1) := ⟨by simp, fun v => by simpa [w904492.v999155.v957874] using h₀.2 v⟩
  have hbot := w904492.w599708 (M := A.M) (p := ((0 : ℚ), (1 : ℚ))) (by simp) e
  simp only [neg_zero] at hbot
  simp only [v569334, w373349, w408247, Int.cast_zero, hbot, w907311]
  rw [← w904492.v999155.w933833 (D := E.tov999155) hoff e, v747052.Sub.v116500, inf_comm]

theorem w151285 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.v968609 S) :
    d.deg (w373349 (w995356 e) S) ≤ d.deg S + 2 * w894435 (2 * e + 1) := by
  set p : Matrix (Fin e) (Fin (e + 1)) ℤ := w051120 ℤ Fin.succ
  have hT : A.v968609 (w373349 (w995356 e) S) := w807091 _ hS
  have w266882 : w373349 p (w373349 (w995356 e) S) = S := by
    rw [w373349, w373349, v747052.Sub.v708928, w481759 ℚ (w694339 e), v747052.Sub.v117787]
  have hnorm : w027489 (w837720 ℚ p) 1 := fun i j => by
    simp [w837720, p, w051120]
    split_ifs <;> simp
  have w573381 := d.w843038 hT one_pos hnorm
  rw [d.w830389 hT] at w573381
  simp [v622112.w907786, w266882, show e + 1 + e = 2 * e + 1 by ring] at w573381
  have w240723 : 0 ≤ A.v918804 p (w373349 (w995356 e) S) := by simp [w604224 (d.summable _ _ hT)]
  linarith [d.nonpos _ (w943417 p hT)]

theorem w174781 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.v968609 S) : d.w907786 S (ev 0 e) ≤ 2 * w894435 (e + 1) := by
  have hnorm : w027489 (w837720 ℚ (ev 0 e)) 1 := fun k i => by
    simp [w837720, w606511, abs_pow, pow_le_one₀]
  simpa [d.w830389 hS] using d.w843038 hS one_pos hnorm

theorem w711944 (h₀ : E.w932892 (0, 1)) (e : ℕ) : A.v918804 (ev 0 (e + 1)) (E.w915440 (e + 1)) ≤
    d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1)) + 4 * w894435 (2 * e + 2) := by
  have hW := w797744 E.tov999155 E.fin
  have w441061 := w938356 E h₀ e ▸ w151285 d (hW e)
  have w573381 := w174781 d (hW (e + 1))
  unfold v622112.w907786 at w573381
  linarith [d.nonpos _ (w807091 (w837720 ℚ (ev 0 (e + 1))) (hW (e + 1))),
    w818903 (show e + 1 + 1 ≤ 2 * e + 2 by omega), w818903 (show 2 * e + 1 ≤ 2 * e + 2 by omega)]

theorem w587268 (hR : 1 ≤ E.w492462) : 1 ≤ E.H := by
  obtain ⟨v⟩ : Nonempty (Fin k) := by
    by_contra hk
    simp [w904492.v999155.w492462, not_nonempty_iff.1 hk] at hR
  by_contra hH
  have hz : E.w858857 v = 0 := by
    ext i j
    have h := Finset.sup_le_iff.1 (E.bound v) (i, j) (Finset.mem_univ _)
    simp only [Matrix.zero_apply] at h ⊢
    omega
  simpa [hz] using E.one v

theorem w716618 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * w894435 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have w119855 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have w570746 : (2 : ℝ) * (4 * R) ≤ (2 * H * R) ^ 3 := by
    have h := one_le_mul_of_one_le_of_one_le w119855 hR1
    nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ R) w119855,
      mul_le_mul h h zero_le_one (by positivity)]
  have w463900 := Real.log_le_log (by positivity) w570746
  simp only [w894435, Real.log_pow] at w463900 ⊢
  push_cast at w463900 ⊢
  nlinarith [mul_le_mul_of_nonneg_left w463900 (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)]

def w099884 (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.w492462), A.w884184 ℓ (ev 0 (e + 1)) (E.w915440 (e + 1))

theorem w398764 (ℓ : Nat.Primes) : 0 ≤ w099884 E ℓ :=
  Finset.sum_nonneg fun _ _ => by simp [w868590]

theorem w023525 (h₀ : E.w932892 (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, w099884 E ℓ * Real.log ℓ ≤ -d.deg (E.w915440 (2 * E.w492462)) + 2 * E.w492462 * (4 * w894435 (4 * E.w492462)) := by
  have hW := w797744 E.tov999155 E.fin
  simp only [w099884, mul_comm _ (Real.log _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun e => d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1)) + 4 * w894435 (4 * E.w492462)) fun e he => ?_).trans ?_
  · have h := w711944 d E h₀ e
    unfold v746865.v918804 at h
    linarith [(w337974 (d.summable (ev 0 (e + 1)) _ (hW (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (by simp [w868590]),
      w818903 (show 2 * e + 2 ≤ 4 * E.w492462 by simp at he; omega)]
  · rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun e => d.deg (E.w915440 e)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [d.nonpos _ (hW 0)]

theorem w752800 {C₀ C : ℝ} (hC₀ : d.w755707 C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.w932892 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, w099884 E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · simp [w099884, hR, Finset.sum_nonneg fun v _ => d.w285291 (E.fin v)]
  have hH := w587268 E hR
  have hL : 0 ≤ Real.log (2 * E.H * E.w492462) := Real.log_nonneg (by norm_cast; nlinarith)
  have w800715 := (hC₀ E (2 * E.w492462) (by omega) hR).1
  rw [Finset.sum_neg_distrib] at w800715
  nlinarith [w023525 d E h₀ s, w716618 hR hH,
    mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.w492462 : ℝ)) hL)]

end w357961.w645948
