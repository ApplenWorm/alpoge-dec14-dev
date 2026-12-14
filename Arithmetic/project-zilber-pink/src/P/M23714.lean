module
public import P.M06398
public import P.M38376
public import P.M77087
public import P.M08063
public import P.M38359
public import P.M34558
public import P.M57924
public import P.M81228
public import P.M70872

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

theorem w377691 {B : ℕ} (hB : 2 ≤ B) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B ∧
    Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B ≤ 10 / (B : ℝ) ^ 2 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hinv : 0 ≤ 1 / (B : ℝ) := by positivity
  have w308160 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith)
  have w239942 : Real.log (1 + 1 / (B : ℝ)) ≤ 1 / B := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by linarith)
    linarith
  unfold w296632 w478834
  have hL : 0 ≤ 8 * (1 / (2 * (B : ℝ) + 2)) := by positivity
  have hG : 0 ≤ ((B : ℝ) + 5) / ((B : ℝ) + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  calc Real.log (1 + 1 / (B : ℝ)) * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1))
      ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by gcongr
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (B : ℝ)]

theorem w653365 {B : ℕ} {ℓ : ℝ} (hB : 2 ≤ B) (hℓ : 200 ≤ ℓ) (w463900 : Real.log B ≤ ℓ) :
    (w492865 B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h4 : (1 : ℝ) ≤ ((B : ℝ) + 4) ^ 4 := one_le_pow₀ (by linarith)
  have w379370 : (1 : ℝ) ≤ 24 * ((B : ℝ) + 4) ^ 4 := by linarith
  have w308160 : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := Real.log_nonneg w379370
  have hx0 : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) := by positivity
  have hc := Nat.ceil_lt_add_one hx0
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 24 ≤ 23 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num); linarith
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h2 : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have hR : (w492865 B : ℝ) ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) + 1 := by
    unfold w492865; linarith
  have hA : 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 2 * (9 * (B : ℝ) ^ 2) * (31 + 4 * ℓ) := by
    gcongr
  have w347809 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hℓ (show (0 : ℝ) ≤ (B : ℝ) ^ 2 by positivity)]

theorem w902487 {m B : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hB : 2 ≤ B) (w536209 : B ≤ w592532 m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (w721472 : 0 < wd) :
    wd ≤ w615563 m wd r B ∧ w615563 m wd r B ≤ 3 * m * wd / B := by
  have w220255 : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ m by linarith)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have w116257 : 4 * (B + 1) ≤ w985889 (w592532 m) := by
    unfold w985889; unfold w592532 at w536209 ⊢; omega
  have w518073 : w985889 (w592532 m) ≤ m := by
    unfold w985889 w592532; omega
  have w910973 : 4 * ((B : ℝ) + 1) ≤ (w985889 (w592532 m) : ℝ) := by exact_mod_cast w116257
  have w087524 : (w985889 (w592532 m) : ℝ) ≤ m := by exact_mod_cast w518073
  have hg1 : 1 ≤ w478834 B := by
    unfold w478834; rw [le_div_iff₀ (by positivity)]; linarith
  have hg2 : w478834 B ≤ 7 / 3 := by
    unfold w478834; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hr1, w367731⟩ := hr
  have w646646 : (0 : ℝ) ≤ (w985889 (w592532 m) : ℝ) := by positivity
  unfold w615563
  constructor
  · have w153144 : 2 * (B : ℝ) ≤ w478834 B * (w985889 (w592532 m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ w478834 B * (w985889 (w592532 m) : ℝ) * r := by       gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right w153144 w721472.le]
  · have w153144 : w478834 B * (w985889 (w592532 m) : ℝ) * r ≤ 6 * m := by
      calc w478834 B * (w985889 (w592532 m) : ℝ) * r ≤ 7 / 3 * (m : ℝ) * 2 := by
            gcongr
        _ ≤ 6 * m := by linarith [show (0 : ℝ) ≤ m by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hwB : 0 ≤ wd * (B : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right w153144 hwB]

theorem w678340 (M : ℕ) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
    (fun _ _ _ => by positivity)

theorem w152742 {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (w721472 : 0 < wd)
    (hℓ : 200 ≤ ℓ) (w463900 : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B *
        (w492865 B : ℝ) * w615563 m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B *
        (w492865 B : ℝ) ≤ 910 * ℓ * m) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hcg : w592532 m ≤ m := by unfold w592532; omega
  have w837082 : ∀ B ∈ Finset.Icc 2 (w592532 m), Real.log B ≤ ℓ := by
    intro B hB
    have w347809 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have w536209 : (B : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hB).2.trans hcg
    have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    exact (Real.log_le_log this w536209).trans w463900
  have hwn : ∀ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B *
      (w492865 B : ℝ) ≤ 910 * ℓ := by
    intro B hB
    have w347809 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast w347809
    obtain ⟨h0, h1⟩ := w377691 w347809
    have hN := w653365 w347809 hℓ (w837082 B hB)
    calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
      _ = 910 * ℓ := by field_simp; ring
  constructor
  · have w220495 : ∀ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B *
        (w492865 B : ℝ) * w615563 m wd r B ≤ 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by
      intro B hB
      have w347809 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
      obtain ⟨hlo, hhi⟩ := w902487 hm w347809 (Finset.mem_Icc.mp hB).2 hr w721472
      have h0 := (w377691 w347809).1
      calc _ ≤ 910 * ℓ * (3 * m * wd / B) :=
            mul_le_mul (hwn B hB) hhi (le_trans w721472.le hlo) (by positivity)
        _ = 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by ring
    calc _ ≤ ∑ B ∈ Finset.Icc 2 (w592532 m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum w220495
      _ = 2730 * ℓ * m * wd * ∑ B ∈ Finset.Icc 2 (w592532 m), (1 / (B : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          gcongr
          refine (w678340 _).trans ?_
          have hc : Real.log (w592532 m) ≤ Real.log m := by
            rcases Nat.eq_zero_or_pos (w592532 m) with h | h
            · rw [h]; simp; exact Real.log_nonneg (by linarith)
            · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcg)
          linarith
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (w592532 m), 910 * ℓ := Finset.sum_le_sum hwn
      _ = (Finset.Icc 2 (w592532 m)).card * (910 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (910 * ℓ) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (show w592532 m + 1 - 2 ≤ m by omega)
      _ = 910 * ℓ * m := by ring


theorem w458409 {m : ℕ} (hm : (10 : ℝ) ^ 6 ≤ m) : 2 ≤ w592532 m := by
  have hm' : 10 ^ 6 ≤ m := by exact_mod_cast hm
  unfold w592532
  omega

theorem w947960 (B₁ : ℕ) : 0 ≤ w039292 B₁ := by
  unfold w039292 w985889
  have : (1 : ℝ) ≤ ((4 * (B₁ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * (B₁ + 1))
  have := Real.log_nonneg this
  linarith

theorem w469502 {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (w721472 : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : w698318 m k wd r μ i ≤ w039292 (w592532 m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [w080567 w721472 hr hk hμ i]
    exact w947960 _
  · replace hμ := not_le.mp hμ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 : 0 ≤ μ / (r * wd) := by
      have : 0 < r * wd / (2 * k) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    exact (w071445 m k w721472 hr μ i).trans (w774446 (w458409 hm) h0 i)

theorem w322024 {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : w063852 k lam μ ≤ 1 := by
  unfold w063852
  rcases le_or_gt 0 μ with h | h
  · have h1 := min_le_left 1 (μ * k / lam)
    have : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 := min_le_right 1 (μ * k / lam)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : μ * k / lam ≤ μ / lam := (div_le_div_iff_of_pos_right hl).2 (by nlinarith)
    have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

theorem w530624 {m B : ℕ} {wd r : ℝ} (hB : 1 ≤ B) (w721472 : 0 < wd) (hr : 0 < r) : 0 < w615563 m wd r B := by
  unfold w615563 w478834 w985889
  have : (0 : ℝ) < B := by exact_mod_cast hB
  positivity

theorem w508492 {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (w721472 : 0 < wd) (hr : 0 < r) :
    w849085 (2 * m) (fun i μ => (w698318 m k wd r μ i).toNNReal) := by
  refine ⟨fun i => (w410597 m k wd r i).real_toNNReal,
    ⟨(w039292 (w592532 m)).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (w469502 hm hk w721472 hr μ i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (w261780 m k wd r μ (Nat.le_succ i)), fun i hi => ?_⟩
  funext μ
  show (w698318 m k wd r μ i).toNNReal = 0
  suffices h : w698318 m k wd r μ i = 0 by rw [h]; simp
  unfold w698318
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Finset.mem_Icc] at hB
  have hB' : B ≤ m / 4 - 1 := hB.2
  have hz := w825613.w088863 (w322024 hk (w530624 (m := m) (B := B) (by omega) w721472 hr) μ)
    (B := B + 5) (by omega) (w492865 B) (i := i) (by omega)
  push_cast at hz
  rw [hz, mul_zero]

theorem w339654 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B := by
  have h1 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity])
  unfold w296632 w478834
  positivity

theorem w614671 {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (w592532 m), (Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal •
      v872073 (w063852 k (w615563 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (w492865 B)) i μ : ℝ) =
      w698318 m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, w608685]
  unfold w698318
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (w339654 B)]
  push_cast
  ring


theorem w998885 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.v753664 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem w977187 (A α : ℕ) (x : ℝ) :
    (v117186 A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  simp only [v117186, Real.coe_toNNReal', NNReal.coe_min, NNReal.coe_one]
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem w174651 {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  have h4 : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have h0 : 0 ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hS _
  exact (pow_le_pow_iff_left₀ (n := 4) hx h0 (by norm_num)).mp (by rw [h4]; exact h)

theorem w932095 {h m : ℕ} {ℓ : ℝ} (hm : (1 : ℝ) ≤ m) (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6)
    (w463900 : Real.log m ≤ ℓ) : (h : ℝ) ≤ 2 + 12 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : 0 ≤ Real.log m := Real.log_nonneg hm
  nlinarith

end w115451
end w883580
