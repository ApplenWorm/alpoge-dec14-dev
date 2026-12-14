module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

private theorem w348027 (f : ℤ[X]) (n : ℕ) :
    Function.Periodic (fun m : ℕ => (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)) n := by
  intro m
  have h := Polynomial.sub_dvd_eval_sub ((m + n : ℕ) : ℤ) ((m : ℕ) : ℤ) f
  rw [show ((m + n : ℕ) : ℤ) - ((m : ℕ) : ℤ) = n by push_cast; ring] at h
  exact propext (dvd_iff_dvd_of_dvd_sub h)

private theorem w612591 (f : ℤ[X]) (n a : ℕ) :
    {m ∈ Finset.Ico a (a + n) | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card = w576438 f n := by
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ (w348027 f n), w576438,
    Nat.count_eq_card_filter_range]

private theorem w670639 (f : ℤ[X]) (n X : ℕ) :
    w838816 f n (X + n) = w838816 f n X + w576438 f n := by
  have hI : ∀ Y : ℕ, Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := fun Y => (Finset.Ico_add_one_right_eq_Icc 1 Y).symm
  rw [w838816, w838816, hI, hI, ← w612591 f n (X + 1),
    show X + n + 1 = X + 1 + n by ring,
    ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ X + 1) (by omega : X + 1 ≤ X + 1 + n),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem w653350 (f : ℤ[X]) (n Q R : ℕ) :
    w838816 f n (n * Q + R) = Q * w576438 f n + w838816 f n R := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show n * (Q + 1) + R = n * Q + R + n by ring, w670639, ih]
    ring

private theorem w490984 (f : ℤ[X]) (n X : ℕ) (hX : X ≤ n) : w838816 f n X ≤ w576438 f n := by
  have h := w653350 f n 1 0
  simp only [mul_one, add_zero, one_mul] at h
  have h0 : w838816 f n 0 = 0 := by simp [w838816]
  rw [h0, add_zero] at h
  rw [← h]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hX))

theorem w348395 : w417253 := by
  intro f n X hn
  have hX := (Nat.div_add_mod X n).symm
  set Q := X / n
  set R := X % n
  have hR : R ≤ n := (Nat.mod_lt X (by omega)).le
  have hD := w490984 f n R hR
  have hc : w838816 f n X = Q * w576438 f n + w838816 f n R := by
    rw [hX]; exact w653350 f n Q R
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have w978978 : (X : ℝ) = n * Q + R := by exact_mod_cast hX
  have hsplit : (X : ℝ) * w576438 f n / n = Q * w576438 f n + R * w576438 f n / n := by
    rw [w978978]; field_simp
  have hρ : (0 : ℝ) ≤ w576438 f n := by positivity
  have w201026 : (R : ℝ) * w576438 f n / n ≤ w576438 f n := by
    rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) hρ
  have w221876 : (0 : ℝ) ≤ R * w576438 f n / n := by positivity
  have hD' : (w838816 f n R : ℝ) ≤ w576438 f n := by exact_mod_cast hD
  rw [hc, hsplit]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg (w838816 f n R) : (0 : ℝ) ≤ _)]

end w439130.w859866
