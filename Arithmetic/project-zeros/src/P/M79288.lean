module

public import P.M71440
public import P.M04769
public import P.M35918
public import P.M99748

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w513008

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355 w920300.v599355.w148757

open Classical

theorem w562075 {c c' : ℕ} {Θ h η : ℝ} {sc : w816080} {n M M' : ℕ} (hs : w692662 c Θ sc.T h sc.Y η n M)
    (hn : sc.n = n) (hc : c' ≤ c) (hM : M' ≤ M) : v274379 c' Θ sc h η M' where
  ge := hs.ge
  pow_le := le_trans (pow_le_pow_right₀ (by linarith [hs.ge]) hc) hs.pow_le
  names := le_trans (Nat.cast_le.mpr hM) hs.names
  eta := hs.eta
  w370372 := by rw [hn]; exact hs.w370372
  hT := hs.hT
  w910063 := hs.w910063
  w536597 := hs.w536597
  w917391 := by rw [hn]; exact hs.w917391

theorem w100122 {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 10000) : Real.exp (w355499 η * η) ≤ 2 := by
  have h1 : (w355499 η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold w355499; exact (Int.ceil_lt_add_one _).le
  have h2 : (w355499 η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  calc Real.exp (w355499 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
    _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]

theorem w436750 {η : ℝ} (hη : 0 < η) : (0 : ℤ) ≤ w355499 η := by
  unfold w355499
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem w078909 (a : w189047) (ha : ∀ j k, a j k ≤ 1) {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 10000) (m : ℕ) :
    w189047.wt a η m 0 (w355499 η) ≤ m := by
  calc w189047.wt a η m 0 (w355499 η) ≤ m * (Real.exp (w355499 η * η) - 1) :=
        w765526 a ha hη.le m (w436750 hη)
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith [w100122 hη w387727]) (Nat.cast_nonneg _)
    _ = m := mul_one _

theorem w197878 (f : ℤ → ℕ) (j : ℕ) (k : ℤ) : w189047.w225257 f j k ≤ 1 := by
  unfold w189047.w225257
  split_ifs <;> simp

theorem w106499 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) {e₀ side : ℕ} (E : ℝ) (hh : 0 ≤ h)
    (hη : 0 < η) (w387727 : η ≤ 1 / 10000) (he : e₀ ≤ side) :
    w330231 h η m f (fun s => if s = 0 then e₀ else side) E ≤
      h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) + h * (Fintype.card Λ * (m + 1)) * E := by
  unfold w330231
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have w463900 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w220495 : ∀ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) *
      (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ m * (side * Real.log 2) := by
    intro α
    have hw := w078909 (w323308 m f α) (fun j k => w197878 _ j k) hη w387727 m
    have hw0 := w716387 (w323308 m f α) hη.le m 0 (w355499 η)
    have hs : (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) ≤ side := by
      simp only
      split_ifs
      · exact_mod_cast he
      · exact le_rfl
    have hs0 : (0 : ℝ) ≤ (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc w189047.wt (w323308 m f α) η m 0 (w355499 η) *
          (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2
        ≤ m * side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hw hs hs0 (Nat.cast_nonneg _)) w463900
      _ = m * (side * Real.log 2) := by ring
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => w220495 α
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  rw [hcard]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith
