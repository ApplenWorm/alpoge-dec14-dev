module
public import P.M06398
public import P.M38376
public import P.M77087
public import P.M74296
public import P.M08063
public import P.M00877
public import P.M38359
public import P.M34558
public import P.M57924
public import P.M23714

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace w115451
open w883580.v088177


theorem w727435 {w : w178017} {ω : v052466} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} (hreg : w913560 ω S G) (w829658 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (w807260 : 0 < wd)
    (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (w735668 : w323743 ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (w716695 : w323743 ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (w844297 : (h : ℝ) ≤ 14 * m) (w351207 : (m : ℝ) ^ 50 ≤ S)
    (w004413 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (w743664 : T ≤ G / 2)
    (w813126 : 4 * S ^ 47 ≤ wd) (w633831 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (w070144 : w.v753664 ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (w698318 m k wd r μ i).toNNReal) (fun _ => q₁) H₀ e₀) :
    w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (v117186 (2 ^ h) a (w698318 m k wd r μ i / w039292 (w592532 m))).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have w088852 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w829658
  have hm0 : (0 : ℝ) < m := by linarith
  have w103165 : S ^ 50 ≤ G := hreg.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans w351207
  have w949088 : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := w458409 w829658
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
    apply w174651 (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, w849085 (2 * m) ((fun (_ : Nat.Primes) i μ => (w698318 m k wd r μ i).toNNReal) P) :=
    fun _ _ => w508492 w829658 hk w807260 hr0
  have w814100 : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (w698318 m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ w039292 (w592532 m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (w685803 m k wd r μ i)]
    exact w469502 w829658 hk w807260 hr0 μ i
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
  have hL := w130911 w hreg w334481 w650868 w536155 hq₁ w735668 w716695 ha w814100 hB he w070144
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (v117186 (2 ^ h) a (w698318 m k wd r μ i / w039292 (w592532 m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (w698318 m k wd r μ i).toNNReal) P i μ : ℝ) / w039292 (w592532 m) - α))) := by
    funext P α i μ
    rw [w977187]
    simp only [Real.coe_toNNReal _ (w685803 m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine w998885 hL ?_ ?_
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

theorem w612001 {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (w829658 : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (w655779 : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (w496657 : Real.log m ≤ ℓ) (w364097 : ℓ ≤ m)
    (w271826 : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (w592532 m)) (hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S)
    (w217237 : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (w532320 : (0 : ℝ) < k) (w438126 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((w492865 B : ℕ) : ℝ) ≤ Real.sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ w615563 m wd r B / k ∧ w615563 m wd r B ^ c ≤ Y ∧ w615563 m wd r B ^ 3 ≤ G ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (w492865 B : ℝ) / S) ≤ 1 / 2 ∧
      (w492865 B : ℝ) * w615563 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨w347809, w332441⟩ := Finset.mem_Icc.mp hB
  have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at w829658 ⊢; linarith)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w829658
  have hm0 : (0 : ℝ) < m := by linarith
  have w122429 : (0 : ℝ) ≤ ℓ := by linarith
  have w807260 : (0 : ℝ) < wd := by linarith
  have w536209 : B ≤ m := by unfold w592532 at w332441; omega
  have w200665 : (B : ℝ) ≤ m := by exact_mod_cast w536209
  have w392928 : (2 : ℝ) ≤ B := by exact_mod_cast w347809
  have w837082 : Real.log B ≤ ℓ := (Real.log_le_log (by linarith) w200665).trans w496657
  have hN := w653365 w347809 hℓ w837082
  obtain ⟨w547309, hW⟩ := w377691 w347809
  obtain ⟨w857932, w273228⟩ := w902487 w829658 w347809 w332441 hr w807260
  rw [Real.coe_toNNReal _ w547309]
  have w146360 : 0 ≤ w615563 m wd r B := by linarith
  have w750927 : w615563 m wd r B ≤ 2 * m * wd := by
    have h1 : 3 * m * wd / B ≤ 3 * m * wd / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) w392928
    have h2 : (0 : ℝ) ≤ m * wd := by positivity
    linarith
  have w391504 : (B : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) w200665 2
  have w194011 : (w492865 B : ℝ) ≤ 91 * (m : ℝ) ^ 2 * ℓ := by
    have := mul_le_mul_of_nonneg_right w391504 w122429
    linarith
  have w595136 : (0 : ℝ) ≤ w492865 B := Nat.cast_nonneg _
  have w556780 : Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B * w492865 B ≤ 910 * ℓ := by
    have h1 := mul_le_mul hW hN w595136 (by positivity)
    have h2 : 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) = 910 * ℓ := by
      field_simp; ring
    linarith
  have w078760 : 91 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w304552 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hm1 hm0.le
    linarith
  have w676891 : 91 * (m : ℝ) ^ 2 * ℓ ≤ 91 * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left w364097 (by positivity : (0 : ℝ) ≤ 91 * (m : ℝ) ^ 2)
    linarith
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2) w655779
    linarith
  have w734498 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
    rw [pow_succ _ 2]; linarith
  have hmm : 200 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show (200 : ℝ) ≤ m by linarith) hm0.le
    rw [sq]; linarith
  have w643135 : 18200 * (m : ℝ) ≤ S := by linarith
  have w193606 : w615563 m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right w304552 w807260.le
    linarith
  refine ⟨by omega, by unfold w592532 at w332441; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [le_div_iff₀ w532320]
    linarith
  · refine (pow_le_pow_left₀ w146360 ?_ c).trans hXY
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd))
    linarith
  · calc w615563 m wd r B ^ 3 ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 3 := pow_le_pow_left₀ w146360 w193606 3
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ G := hG
  · have w503436 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) w392928 2
      norm_num at this ⊢; linarith
    have h1 : 10 / (B : ℝ) ^ 2 ≤ 10 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) w503436
    linarith
  · have h1 : Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B * (10 * (w492865 B : ℝ) / S) =
        10 * (Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B * w492865 B) / S := by ring
    rw [h1, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left w364097 (by norm_num : (0 : ℝ) ≤ 18200)
    linarith
  · have w333658 : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 := by positivity
    have w991037 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg  w122429 c
    have s1 : (w492865 B : ℝ) * w615563 m wd r    B ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd) :=
      mul_le_mul w194011 w750927 w146360 (by positivity)
    have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s1 w333658) w991037
    have e1 : (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m     * wd) * (2 * m * ℓ ^ 2) * ℓ ^ c =
        364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3) :=   by ring
    have w624511 := mul_le_mul_of_nonneg_left w271826 (by positivity : (0 : ℝ) ≤ 364 * (m : ℝ) ^ 4 * wd)
    have hA : (2 : ℝ) ≤ (m : ℝ) ^ 3 * wd ^ 3 :=   by
      have h1 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by linarith
      have h2 : (1 : ℝ) ≤ wd ^ 3 := one_le_pow₀   w655779
      have := mul_le_mul h1 h2 (by norm_num) (by  positivity)
      linarith
    have w886459 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd)
    have e2 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256  * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^ 3 * wd ^ 3)) := by ring
    have w694113 : 364 * (m : ℝ) ^ 4 * wd * m = 364 * ((m : ℝ) ^ 5 * wd) := by ring
    have w966046 : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd := by positivity
    calc (w492865 B : ℝ) * w615563 m wd r B *     (2 * m * ℓ ^ 2) * ℓ ^ c
        ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd)   * (2 * m * ℓ ^ 2) * ℓ ^ c := s2
      _ = 364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3)    := e1
      _ ≤ 364 * (m : ℝ) ^ 4 * wd * m := w624511
      _ = 364 * ((m : ℝ) ^ 5 * wd) := w694113
      _ ≤ 256 * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^    3 * wd ^ 3)) := by linarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := e2.symm
      _ ≤ G := hG

end w115451
end w883580
