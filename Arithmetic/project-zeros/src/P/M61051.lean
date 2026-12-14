module

public import P.M51188
public import P.M26220
public import P.M34049
public import P.M11065

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w275606 (ω : v052466) {x y : w.A.M.F} {R R' B B' e e' S : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (hx : w.v090508 x R B e)
    (hy : w.v090508 y R' B' e') :
    w.v090508 (x ⊞₂ y) (R + R' + 1 / S) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) (e + e' + 1 / S) := by
  obtain ⟨u, hu, hdu⟩ := hx
  obtain ⟨v, w573381, w672845⟩ := hy
  have hS0 : 0 < S := by linarith
  obtain ⟨z, hz, w441784, -⟩ := w429240 w.w727006 ω hS le_rfl (by rw [div_le_one hS0]; linarith)
    hR hR' hB hB' hΛ hu w573381
  refine ⟨z, hz, ?_⟩
  calc dist z (x ⊞₂ y) ≤ dist z (u ⊞₂ v) + dist (u ⊞₂ v) (x ⊞₂ y) := dist_triangle _ _ _
    _ ≤ 1 / S + (dist u x + dist v y) := add_le_add w441784 (w933315 _ _ _ _)
    _ ≤ e + e' + 1 / S := by linarith

private theorem w380501 {T : ℝ} (hT : 100 ≤ T) : w001460 (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have w404670 : 0 < T := by linarith
  unfold w001460
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul w404670.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have w694113 : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have w033666 : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [w694113, w033666]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

theorem w563354 {sc : w816080} (he : sc.e ≤ (sc.T ^ 2)⁻¹) {w430436 w027923 : ℕ} [NeZero w430436] [NeZero w027923]
    {a c : ℕ → ℝ → ℝ≥0} (w611616 : w.w514595 sc w430436 a) (w269734 : w.w514595 sc w027923 c) {B : w131897 → ZMod w430436} {V : w131897 → ZMod w027923}
    (hB : w369767 B) (hV : w369767 V) :
    sc.ω.w953472 (3 / sc.T) fun P =>
      ∀ E F : w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 E → w369767 F →
        v780494 (fun o => E o ≠ w398963 _ (w136914 B) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        v780494 (fun o => F o ≠ w398963 _ (w136914 V) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        dist (w.A.w420401 P (w611616.Y B ⊞₂ w269734.Y V)) (w.v439092 P sc.n a E ⊞₂ w.v439092 P sc.n c F) ≤ 5 / sc.T := by
  classical
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have he0 := sc.w126749
  have hG : sc.T ≤ sc.G := sc.w935568
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have w179835 : 0 < sc.T⁻¹ := by positivity
  have he1 : sc.e ≤ sc.T⁻¹ / 100 := by
    have : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
    rw [this] at he
    nlinarith
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ w404670]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ w404670.ne'
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.w840497]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one w179835.le (by linarith) (by norm_num)
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have w768970 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.w694196 P hP).2 _
  have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
    intro Q _ hQ P hP
    have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [div_le_iff₀ w307765]
    have := w768970 P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.w694196 P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.w746105
  obtain ⟨w266233, w583256⟩ := w178017.w223076.w124723 w w611616.tow223076 w611616.w321324 w611616.le_one hτ' hτ2 (hq w430436 w611616.hat) hh
  obtain ⟨w251983, w261068⟩ := w178017.w223076.w124723 w w269734.tow223076 w269734.w321324 w269734.le_one hτ' hτ2 (hq w027923 w269734.hat) hh
  have w374197 := w266233.names B hB
  have w451763 := w251983.names V hV
  rw [w583256] at w374197
  rw [w261068] at w451763
  obtain ⟨yx, hyx, hdx⟩ := w611616.approx B hB
  obtain ⟨w580876, w315725, hdy⟩ := w269734.approx V hV
  set S := sc.G * sc.T ^ 2 with w677583
  have w944431 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have w736210 : 0 ≤ sc.G := by linarith
  have w232560 : sc.G * (100 * sc.T) ≤ S := mul_le_mul_of_nonneg_left w944431 w736210
  have hS1 : 100 * sc.T ≤ S := by nlinarith
  have hS : 100 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have w707638 : sc.G ≤ S := by nlinarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, w677583]
      have : sc.e * sc.T ^ 2 ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at h
      nlinarith
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [sc.w659948]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, -, hz, w892596⟩ := w429240 w.w727006 sc.ω hS le_rfl hδ1 w707638 w707638 w707638 w707638 hΛ hyx w315725
  have hδ : 1 / S ≤ sc.T⁻¹ / 100 := by
    rw [div_le_iff₀ hS0]
    have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ w404670.ne'
    nlinarith
  have hk := w380501 hT
  have w264725 := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω w374197 w451763) w892596
  refine v052466.w953472.mono sc.ω w264725 ?_ ?_
  · rw [show (3 : ℝ) / sc.T = 3 * sc.T⁻¹ from div_eq_mul_inv _ _]; linarith
  rintro P - ⟨⟨hx, hy⟩, w922698, -⟩ E F hE hF w655835 w608906
  have hxE := hx E ⟨hE, w655835⟩
  have w726112 := hy F ⟨hF, w608906⟩
  have d1 : dist (w.A.w420401 P (w611616.Y B ⊞₂ w269734.Y V)) (w.A.w420401 P z) ≤ sc.e + sc.e + 1 / S := by
    refine (w.w429674 P _ _).trans ?_
    calc dist (w611616.Y B ⊞₂ w269734.Y V) z ≤ dist (w611616.Y B ⊞₂ w269734.Y V) (yx ⊞₂ w580876) + dist (yx ⊞₂ w580876) z :=
          dist_triangle _ _ _
      _ ≤ (dist (w611616.Y B) yx + dist (w269734.Y V) w580876) + 1 / S := by
          refine add_le_add (w933315 _ _ _ _) ?_
          rw [dist_comm]; exact hz
      _ ≤ sc.e + sc.e + 1 / S := by rw [dist_comm (w611616.Y B), dist_comm (w269734.Y V)]; linarith
  have d3 : dist (w.A.w420401 P yx ⊞₂ w.A.w420401 P w580876) (w.A.w420401 P (w611616.Y B) ⊞₂ w.A.w420401 P (w269734.Y V)) ≤
      sc.e + sc.e :=
    (w933315 _ _ _ _).trans (add_le_add ((w.w429674 P _ _).trans hdx) ((w.w429674 P _ _).trans hdy))
  have w485701 : dist (w.A.w420401 P (w611616.Y B) ⊞₂ w.A.w420401 P (w269734.Y V)) (w.v439092 P sc.n a E ⊞₂ w.v439092 P sc.n c F) ≤
      (sc.e + 4 * w001460 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) + (sc.e + 4 * w001460 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) :=
    (w933315 _ _ _ _).trans (add_le_add hxE w726112)
  have d := dist_triangle4 (w.A.w420401 P (w611616.Y B ⊞₂ w269734.Y V)) (w.A.w420401 P z)
    (w.A.w420401 P yx ⊞₂ w.A.w420401 P w580876) (w.v439092 P sc.n a E ⊞₂ w.v439092 P sc.n c F)
  have w032385 := dist_triangle (w.A.w420401 P yx ⊞₂ w.A.w420401 P w580876)
    (w.A.w420401 P (w611616.Y B) ⊞₂ w.A.w420401 P (w269734.Y V)) (w.v439092 P sc.n a E ⊞₂ w.v439092 P sc.n c F)
  rw [show (5 : ℝ) / sc.T = 5 * sc.T⁻¹ from div_eq_mul_inv _ _]
  linarith

end w920300.w502244.w658928
