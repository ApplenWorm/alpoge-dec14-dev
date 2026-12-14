module
public import P.M44372
public import P.M70160
public import P.M40170
public import P.M50639
public import P.M04404

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
namespace w115451
open w357961 w357961.w080701 w903466 w883580.Field w883580.v088177

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w727435 {w : w178017 L} {ω : v052466} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} {β : L ≃ₐ[ℚ] L} (hreg : w.w913560 ω S G) (w829658 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k)
    (w807260 : 0 < wd) (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (w735668 : w.w323743 ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (w716695 : w.w323743 ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (w844297 : (h : ℝ) ≤ 14 * m) (w351207 : (m : ℝ) ^ 50 ≤ S)
    (w004413 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (w743664 : T ≤ G / 2)
    (w813126 : 4 * S ^ 47 ≤ wd) (w633831 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (w070144 : w.v753664 ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (w698318 m k wd r μ i).toNNReal) β (fun _ => q₁)
      H₀ e₀) :
    w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (v117186 (2 ^ h) a (w698318 m k wd r μ i / w039292 (w592532 m))).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w829658
  have hm0 : (0 : ℝ) < m := by linarith
  have w103165 : S ^ 50 ≤ G := hreg.1.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans w351207
  have w949088 : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := w883580.w115451.w458409 w829658
  have hmw : (12 : ℝ) ≤ w985889 (w592532 m) ∧ (w985889 (w592532 m) : ℝ) ≤ m := by
    have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at w829658 ⊢; linarith)
    unfold w985889
    constructor
    · exact_mod_cast (show 12 ≤ 4 * (w592532 m + 1) by omega)
    · exact_mod_cast (show 4 * (w592532 m + 1) ≤ m by unfold w592532; omega)
  have w650868 : 1 ≤ w039292 (w592532 m) := by
    unfold w039292
    have h1 : Real.log 2 ≤ Real.log (w985889 (w592532 m) : ℝ) := Real.log_le_log (by norm_num) (by linarith [hmw.1])
    have := Real.log_two_gt_d9
    linarith
  have w536155 : w039292 (w592532 m) ≤ S := by
    unfold w039292
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < w985889 (w592532 m) by linarith [hmw.1])
    have h2 : 6 * (m : ℝ) ≤ S := by
      have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
      linarith [hmp 2 (by norm_num)]
    linarith [hmw.2]
  have w334481 : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply w883580.w115451.w174651 (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, w849085 (2 * m) ((fun (_ : Nat.Primes) i μ => (w698318 m k wd r μ i).toNNReal) P) :=
    fun _ _ => w883580.w115451.w508492 w829658 hk w807260 hr0
  have w814100 : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (w698318 m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ w039292 (w592532 m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (w685803 m k wd r μ i)]
    exact w883580.w115451.w469502 w829658 hk w807260 hr0 μ i
  have w362616 : (h : ℝ) * S ^ 46 ≤ S ^ 47 := by
    rw [pow_succ S 46, mul_comm (S ^ 46)]
    have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
    exact mul_le_mul_of_nonneg_right (by linarith [hmp 2 (by norm_num)]) (by positivity)
  have w571162 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w469436 : 4 * S ^ 47 ≤ S ^ 50 := by
    rw [show S ^ 50 = S ^ 3 * S ^ 47 by ring]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) w088852 3)) (by positivity)
  have hB : H₀ + h * S ^ 46 ≤ G := by linarith
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have h1 : 3 * (h : ℝ) / S ≤ 42 * (m : ℝ) ^ 2 / S := by
      apply div_le_div_of_nonneg_right _ hS0.le
      have := mul_le_mul_of_nonneg_left hm1 hm0.le
      linarith
    have h2 : 9200 * (m : ℝ) ^ 2 / S + 42 * (m : ℝ) ^ 2 / S = 9242 * (m : ℝ) ^ 2 / S := by ring
    linarith
  have w957510 : (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2)]
  have w562121 : 18485 * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 9 := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show (18485 : ℝ) ≤ m by linarith) (pow_pos hm0 8).le
    linarith
  have he : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 1 := by
    have h1 : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans w957510
    have h2 : 18484 * (m : ℝ) ^ 8 / S ≤ 1 := by
      rw [div_le_one hS0]; linarith [hmp 9 (by norm_num)]
    linarith
  have hL := w883580.Field.v690086.w130911 w hreg w334481 w650868 w536155 hq₁ w735668 w716695 ha w814100 hB he w070144
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (v117186 (2 ^ h) a (w698318 m k wd r μ i / w039292 (w592532 m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (w698318 m k wd r μ i).toNNReal) P i μ : ℝ) / w039292 (w592532 m) - α))) := by
    funext P α i μ
    rw [w883580.w115451.w977187]
    simp only [Real.coe_toNNReal _ (w685803 m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine w883580.Field.v690086.w115451.w998885 hL ?_ ?_
  · have hsum : H₀ + h * S ^ 46 ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left w633831 w807260.le
      linarith
    have w966046 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left w633831 w807260.le
      linarith
    calc (2 : ℝ) ^ h / w039292 (w592532 m) * (H₀ + h * S ^ 46)
        ≤ (2 : ℝ) ^ h / w039292 (w592532 m) * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) w650868) w966046
      _ = (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  · have h1 : (2 : ℝ) ^ h / w039292 (w592532 m) * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
      have w076856 : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2 / S := by positivity
      calc (2 : ℝ) ^ h / w039292 (w592532 m) * (e₀ + 3 * h / S)
          ≤ (2 : ℝ) ^ h / w039292 (w592532 m) * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) w650868) w076856
        _ ≤ 18484 * (m : ℝ) ^ 8 / S := w957510
    have h2 : 18484 * (m : ℝ) ^ 8 / S + 1 / S ≤ (m : ℝ) ^ 9 / S := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hS0.le
      have : (1 : ℝ) ≤ (m : ℝ) ^ 8 := one_le_pow₀ hm1
      linarith
    have h3 : (m : ℝ) ^ 9 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hS0 (by positivity)]
      have := hmp 39 (by norm_num)
      calc (m : ℝ) ^ 9 * (m : ℝ) ^ 30 = (m : ℝ) ^ 39 := by ring
        _ ≤ 1 * S := by linarith
    linarith

end w115451
end w883580.Field.v690086
