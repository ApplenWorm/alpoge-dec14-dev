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
  ext i j
  simp [w271316]

theorem w694339 (e : ℕ) : w051120 ℤ (Fin.succ : Fin e → Fin (e + 1)) * w995356 e = 1 := by
  rw [w079189]
  ext i j
  simp [w271316, Matrix.one_apply, Fin.ext_iff]

theorem w938356 (h₀ : E.w932892 (0, 1)) (e : ℕ) :
    v569334 (ev 0 (e + 1)) (E.w915440 (e + 1)) = w373349 (w995356 e) (E.w915440 e) := by
  have off : E.w932892 (0, -1) := ⟨by simp, fun v => by simpa [v999155.v957874] using h₀.2 v⟩
  rw [v569334, w373349, w408247, w907311, w599708 (by simp), ← E.w933833 off e, v116500, inf_comm]
  simp

theorem w151285 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.v968609 S) :
    d.deg (w373349 (w995356 e) S) ≤ d.deg S + 2 * w894435 (2 * e + 1) := by
  have div := d.v463046 hS (p := (0, 1)) isCoprime_one_right
  have split := d.w852024 (v001272.triv A) (w694339 e) hS
  rw [d.w772610, d.w772610, ← d.w830389 hS, w907311] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem w174781 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.v968609 S) : d.w907786 S (ev 0 e) ≤ 2 * w894435 (e + 1) := by
  have norm : w027489 (w837720 ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [w606511, h]
    · simp [w606511, h.ne']
  simpa [d.w830389 hS] using d.w843038 hS one_pos norm

theorem w711944 (h₀ : E.w932892 (0, 1)) (e : ℕ) : A.v918804 (ev 0 (e + 1)) (E.w915440 (e + 1)) ≤
    d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1)) + 4 * w894435 (2 * e + 2) := by
  have word := w797744 E.tov999155 E.fin
  have h₁ := w174781 d (word (e + 1))
  have h₂ := w151285 d (word e)
  have h₃ := d.nonpos _ (w807091 (w837720 ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : w894435 (e + 1 + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  have h₅ : w894435 (2 * e + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  rw [v622112.w907786, w938356 E h₀] at h₁
  linarith

theorem w587268 (hR : 1 ≤ E.w492462) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.w858857 v = 0 := by
    ext i j
    have : (E.w858857 v i j).natAbs ≤ v232916 (E.w858857 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.w858857 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem w716618 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * w894435 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have w837062 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) w837062
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [w894435]
  push_cast at this ⊢
  linarith

def w099884 (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.w492462), A.w884184 ℓ (ev 0 (e + 1)) (E.w915440 (e + 1))

theorem w398764 (ℓ : Nat.Primes) : 0 ≤ w099884 E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem w023525 (h₀ : E.w932892 (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, w099884 E ℓ * Real.log ℓ ≤ -d.deg (E.w915440 (2 * E.w492462)) + 2 * E.w492462 * (4 * w894435 (4 * E.w492462)) := by
  have word := w797744 E.tov999155 E.fin
  have one : ∀ e ∈ Finset.range (2 * E.w492462), ∑ ℓ ∈ s, A.w884184 ℓ (ev 0 (e + 1)) (E.w915440 (e + 1)) * Real.log ℓ ≤
      d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1)) + 4 * w894435 (4 * E.w492462) := fun e he => by
    have part := (w337974 (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have w194281 : w894435 (2 * e + 2) ≤ w894435 (4 * E.w492462) := w818903 (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((w711944 d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.w915440 e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [w099884, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem w752800 {C₀ C : ℝ} (hC₀ : d.w755707 C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.w932892 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, w099884 E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · simpa [w099884, hR] using Finset.sum_nonneg fun v _ => d.w285291 (E.fin v)
  have w868153 := (hC₀ E (2 * E.w492462) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.w492462) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.w492462)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.w492462 : ℝ)) log)
  rw [Finset.sum_neg_distrib] at w868153
  linarith [w023525 d E h₀ s, w716618 hR (w587268 E hR)]

end w357961.w645948
