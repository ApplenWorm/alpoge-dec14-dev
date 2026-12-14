module
public import P.M51577
public import P.M64431
public import P.M90666
public import P.M29147

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w130911 (w : w178017) {ω : v052466} {S G Θ B e : ℝ} {n h q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (hreg : w913560 ω S G) (hh : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (w536155 : Θ ≤ S)
    (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h)) (w604799 : w323743 ω S n fun _ : Fin (2 ^ h) => q)
    (w716695 : w323743 ω S n fun _ : Unit => q₁) {a : Nat.Primes → ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, w849085 n (a P)) (w814100 : ∀ P ∈ ω.S, ∀ m μ, (a P m μ : ℝ) ≤ Θ)
    (hB : B + h * S ^ 46 ≤ G) (he : (2 : ℝ) ^ h * (e + 3 * h / S) ≤ 1)
    (w070144 : w.v753664 ω S n (fun P (_ : Unit) => a P) (fun _ => q₁) B e) :
    w.v753664 ω S n (fun P (α : Fin (2 ^ h)) m μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - α)))
      (fun _ => q) ((2 : ℝ) ^ h / Θ * (B + h * S ^ 46)) ((2 : ℝ) ^ h / Θ * (e + 3 * h / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w109726 : 2 * (2 : ℝ) ^ h ≤ S := by
    set u := S ^ ((1 : ℝ) / 4) with hu
    have hu0 : 0 ≤ u := Real.rpow_nonneg hS0.le _
    have w265392 : u ^ 4 = S := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
      norm_num
    have hu2 : 2 ≤ u := by
      by_contra hc'
      have hc : u < 2 := lt_of_not_ge hc'
      have := pow_lt_pow_left₀ hc hu0 (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at this
      linarith
    have hu3 : (8 : ℝ) ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu2 3
      norm_num at this
      linarith
    have : 2 * u ≤ u ^ 4 := by nlinarith
    linarith
  have w926276 : 3 * S ^ 30 ≤ S ^ 46 := by
    have w306891 : S ≤ S ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
    have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
    rw [this]
    have : (0 : ℝ) ≤ S ^ 30 := by positivity
    nlinarith
  have w938736 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have he1 : e + 3 * h / S ≤ 1 := by
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
      nlinarith
  have w659220 : (3 * h : ℝ) * S ^ 30 ≤ h * S ^ 46 := by
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  set c0 : ℕ := ⌈S ^ 20⌉₊ with hc0
  have w415022 : S ^ 20 ≤ c0 := Nat.le_ceil _
  have w360354 : 0 < c0 := Nat.ceil_pos.2 (by positivity)
  have w480655 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have w759951 : ∀ k, NeZero (q * c0 ^ k) := fun k => ⟨(Nat.mul_pos w480655 (pow_pos w360354 k)).ne'⟩
  have w287464 : w323743 ω S n fun _ : Unit => q := fun _ => w604799 ⟨0, by positivity⟩
  have w424766 : ∀ k ≤ 2 * h, w323743 ω S n fun _ : Unit => q * c0 ^ k := fun k hk =>
    w110003 w287464 (hq₁ ▸ w716695) w480655 (Nat.le_mul_of_pos_right _ (pow_pos w360354 k))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w360354 hk))
  have w536293 : ∀ k, ((q * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (k + 1) : ℕ) : ℝ) := fun k => by
    push_cast
    have : (0 : ℝ) ≤ q * c0 ^ k := by positivity
    calc (q : ℝ) * c0 ^ k * S ^ 20 ≤ q * c0 ^ k * c0 := mul_le_mul_of_nonneg_left w415022 this
      _ = q * c0 ^ (k + 1) := by ring
  have w683593 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by
    have h1 := (w287464 ()).2 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have : ((P : ℕ) : ℝ) ^ n ≤ q := by nlinarith
    calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log hP0 this
      _ ≤ S := (w287464 ()).1
  have w920414 : ∀ r, r ≤ h → w.v753664 ω S n (fun P (β : Fin (2 ^ r)) m μ => w721853 (Θ.toNNReal / 2 ^ r) β (a P m μ))
      (fun _ => q * c0 ^ (2 * (h - r))) (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have e0 : Unit ≃ Fin (2 ^ 0) := ⟨fun _ => ⟨0, by norm_num⟩, fun _ => (), fun _ => rfl, fun k =>
        Fin.ext (by have := k.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp)⟩
      have w055818 : w263960 ω S n fun P (_ : Unit) => a P :=
        ⟨fun P hP => ⟨fun _ => ha P hP, fun _ m μ => (w814100 P hP m μ).trans w536155⟩, by simp; linarith, w683593⟩
      have h0 := (w070144.w472422 (q' := fun _ => q * c0 ^ (2 * (h - 0))) (by funext; simp [hq₁])).v182645
        w055818 e0 (q' := fun _ => q * c0 ^ (2 * (h - 0)))
      refine (h0.w423103 fun P hP => ?_).mono (by simp) (by simp)
      funext β m μ
      have hβ : (β : ℕ) = 0 := by
        have := β.2
        simp only [pow_zero, Nat.lt_one_iff] at this
        exact this
      have hx : a P m μ ≤ Θ.toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le w423507]
        exact w814100 P hP m μ
      simp only [Function.comp_apply, hβ, w721853, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
      exact (min_eq_right hx).symm
    | succ r ih =>
      intro hr1
      have ih' := ih (by omega)
      have w342257 : Θ.toNNReal / 2 ^ r = 2 * (Θ.toNNReal / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      rw [w342257] at ih'
      have w208766 : (r : ℝ) + 1 ≤ h := by exact_mod_cast hr1
      have ht : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) = Θ / 2 ^ r := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ w423507]
          push_cast
          ring
        rw [h1]
        exact (div_le_self w423507 (one_le_pow₀ (by norm_num))).trans w536155
      have hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
        linarith
      have e1 : 2 * (h - r) = (2 * (h - r) - 1) + 1 := by omega
      have e2 : 2 * (h - r) - 1 = 2 * (h - (r + 1)) + 1 := by omega
      have w254759 : ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r)) : ℕ) : ℝ) := by
        have := w536293 (2 * (h - r) - 1)
        rwa [← e1] at this
      have h12 : ((q * c0 ^ (2 * (h - (r + 1))) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) := by
        have := w536293 (2 * (h - (r + 1)))
        rwa [← e2] at this
      have hB' : B + 3 * r * S ^ 30 + 2 * S ^ 30 ≤ G := by
        nlinarith [mul_le_mul_of_nonneg_right w208766 w938736]
      have w681963 : e + 3 * r / S + 2 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 2) / S ≤ 3 * h / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 2 / S = e + (3 * r + 2) / S := by ring
        linarith
      have w764905 := w178017.v753664.w237810 hreg ha w683593 ht hr (Q₀ := q * c0 ^ (2 * (h - r)))
        (Q₁ := q * c0 ^ (2 * (h - r) - 1)) (Q₂ := q * c0 ^ (2 * (h - (r + 1)))) (w424766 _ (by omega))
        (w424766 _ (by omega)) (w424766 _ (by omega)) w254759 h12 hB' w681963 ih'
      refine w764905.mono ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : w.v753664 ω S n (fun P (β : Fin (2 ^ h)) m μ => w721853 (Θ.toNNReal / 2 ^ h) β (a P m μ)) (fun _ => q)
      (B + 3 * h * S ^ 30) (e + 3 * h / S) := (w920414 h le_rfl).w472422 (by funext; simp)
  have w511562 : 0 < Θ := by linarith
  set c : ℝ≥0 := ((2 : ℝ) ^ h / Θ).toNNReal with w839225
  have hc : (c : ℝ) = 2 ^ h / Θ := Real.coe_toNNReal _ (by positivity)
  have hcle : (c : ℝ) ≤ 2 ^ h := by
    rw [hc]
    exact div_le_self (by positivity) hΘ
  have hp0 : (0 : ℝ) < 2 ^ h := by positivity
  have w072016 : w263960 ω S n fun P (β : Fin (2 ^ h)) m μ => w721853 (Θ.toNNReal / 2 ^ h) β (a P m μ) := by
    refine ⟨fun P hP => ⟨fun β => (ha P hP).w721853 _ _, fun β m μ => ?_⟩, ?_, w683593⟩
    · have h1 : ((w721853 (Θ.toNNReal / 2 ^ h) β (a P m μ) : ℝ≥0) : ℝ) ≤ ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 (w336322 _ _ _)
      have h2 : ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) ≤ Θ := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ w423507]
        push_cast
        exact div_le_self w423507 (one_le_pow₀ (by norm_num))
      linarith
    · simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have w602928 : w263960 ω S n (c • fun P (β : Fin (2 ^ h)) m μ => w721853 (Θ.toNNReal / 2 ^ h) β (a P m μ)) := by
    refine ⟨fun P hP => ⟨fun β => ((ha P hP).w721853 _ _).v305283 c, fun β m μ => ?_⟩, w072016.2.1, w683593⟩
    show ((c * w721853 (Θ.toNNReal / 2 ^ h) β (a P m μ) : ℝ≥0) : ℝ) ≤ S
    rw [w839225, w466941 w511562]
    have : ((min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - (β : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    linarith
  have hce : (c : ℝ) * (e + 3 * h / S) ≤ 1 := by
    rw [hc]
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ h / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ h / Θ ≤ 2 ^ h := div_le_self (by positivity) hΘ
      nlinarith
  have hfin : w.v753664 ω S n (c • fun P (β : Fin (2 ^ h)) m μ => w721853 (Θ.toNNReal / 2 ^ h) β (a P m μ))
      (fun _ => q) (c * (B + 3 * h * S ^ 30)) (c * (e + 3 * h / S) + 1 / S) := by
    intro X hX
    exact (hH X hX).smul hreg (w990789 (by linarith) w072016 w604799 hX) (by linarith)
      (w990789 (by linarith) w602928 w604799 hX) (by linarith) he1 hce
  refine (hfin.w423103 fun P _ => ?_).mono ?_ ?_
  · funext β m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact w466941 w511562 h β (a P m μ)
  · rw [hc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hc]

end w883580
