module

public import P.M48366
public import P.M08298
public import P.M59365
public import P.M57808
public import P.M02033
public import P.M65972
public import P.M55053
public import P.M60579

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}

theorem w572299 {T g v s p : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hg : g ≤ T ^ (1 / 1000 : ℝ))
    (hs : |s ^ 2 - g| ≤ 1 / T) (w961853 : 0 ≤ v)
    (w573381 : v ≤ √g + √(2 / T + (T ^ (-((1 / 3 : ℝ) ^ 2))) ^ 2 / 50) + T ^ (-(1 / 20 : ℝ)))
    (hp : g - T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ p) :
    v ^ 2 + s ^ 2 - 2 * p ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
  have w646359 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  have w164070 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) w646359 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear w646359
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 2000 : ℝ) with hP
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  have w846707 : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow w857782 (by norm_num)
  have he0 : 0 ≤ e := by positivity
  have het : e ≤ t := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w038255 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have hinv : 1 / T ≤ t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w654578 : t ^ 2 ≤ t := by nlinarith
  have w432456 : √(2 / T + e ^ 2 / 50) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 2 / T = 2 * (1 / T) := by ring
    have w441559 : e ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ he0 het 2
    nlinarith
  have hsg : √g ≤ P := by
    refine (Real.sqrt_le_sqrt hg).trans (le_of_eq ?_)
    rw [hP, Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]
    norm_num
  have habs := abs_le.mp hs
  have w836543 : 0 < 1 / T := one_div_pos.mpr w404670
  have hgg : √g ^ 2 ≤ g + 1 / T := by
    by_cases w586492 : 0 ≤ g
    · rw [Real.sq_sqrt w586492]
      linarith
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      nlinarith [sq_nonneg s]
  have hv' : v ≤ √g + 3 * t := by linarith
  have h1 : v ^ 2 ≤ √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by
    calc v ^ 2 ≤ (√g + 3 * t) ^ 2 := pow_le_pow_left₀ w961853 hv' 2
      _ = √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by ring
  have h2 : √g * t ≤ P * t := mul_le_mul_of_nonneg_right hsg w846707
  have h3 : t ≤ P * t := le_mul_of_one_le_left w846707 hP1
  have hsum : v ^ 2 + s ^ 2 - 2 * p ≤ 19 * (P * t) := by linarith
  have w462405 : 0 ≤ P * t := by positivity
  have hfin : T ^ (1 / 100 : ℝ) * (P * t) ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
    rw [hP, ht, ← Real.rpow_add w404670, ← Real.rpow_add w404670, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  nlinarith

theorem w976988 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, w841544 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.w514595 sc Q a) → Nonempty (w.w514595 sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.w514595 sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : w551197 w sc q' (fun m μ => min (a m μ) θ), w464626 ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.w514595 sc Q₂ a) → Nonempty (w.w514595 sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ w046715 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), w464626 w046715) →
    ∀ {ζ : w551197 w sc q a} {w154145 : w551197 w sc q fun m μ => min (a m μ) θ}
      {w791017 : w551197 w sc q fun m μ => a m μ - θ}, w464626 ζ → w464626 w154145 → w464626 w791017 →
    w623087 (w145985 θ ζ.tow889322) w791017.tow889322 (v670591 sc 4) := by
  obtain ⟨c, hc⟩ := w185988.w784891
  refine ⟨c, ?_⟩
  rintro w sc q q' Q _ _ _ a θ hT hθ hdvd hq' hQ w869645 ⟨w173335⟩ ⟨w961230⟩ ⟨w254456⟩ hζ' Q₂ _ hQ₂ w435889 ⟨w597115⟩ ⟨w968165⟩ ⟨w119405⟩
    ⟨w046715, w417601⟩ ζ w154145 w791017 hζ w543378 w446229
  intro X hX
  have w740289 := hc (b := fun m μ => min (a m μ) θ) hT hθ (fun m μ => min_le_right _ _) hdvd hq' hQ w869645 hQ₂
    w435889 ⟨w961230⟩ ⟨w968165⟩ hζ' w543378 X hX
  have w800715 := w185988.w403193 hT hθ hQ w869645 hQ₂ w435889 w173335 w254456 w597115 hζ w446229 hX
  have w752278 : w623087 ζ.tow889322 w154145.tow889322
      (√(w817216 sc.n a fun m μ => min (a m μ) θ) + √(2 / sc.T + v670591 sc 2 ^ 2 / 50)) :=
    fun Y hY => w685879 hQ w869645 hT w173335 w961230 w119405 w417601 hζ w543378 hY
  rw [w185988.w801646 w173335 θ] at w752278
  have w469651 := w623087.w145985 θ w752278 X hX
  have w573381 : w225675 ((w145985 θ ζ.tow889322).Y X) ≤ √(w081091 sc.n (fun m μ => a m μ - θ) fun m μ => a m μ - θ) +
      √(2 / sc.T + v670591 sc 2 ^ 2 / 50) + sc.T ^ (-(1 / 20 : ℝ)) := by
    have w631905 : w225675 ((w145985 θ ζ.tow889322).Y X) ≤ dist ((w145985 θ ζ.tow889322).Y X) ((w145985 θ w154145.tow889322).Y X) +
        w225675 ((w145985 θ w154145.tow889322).Y X) := dist_triangle _ _ _
    linarith
  have hg : w081091 sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w722820 : 1 ≤ sc.Y := by linarith [sc.w581903]
    have hs : ∀ m μ, (fun m μ => a m μ - θ) m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(w254456.supp m μ h).1, lt_of_lt_of_le (w254456.supp m μ h).2 sc.w498222⟩
    exact (w957713 w254456.w321324.1 w254456.le_one w722820 hs).trans hT.2.1
  have hsq := w572299 hT.1 hg (w446229.w803044 X hX) (w603083 _) w573381 w800715
  have hd : dist ((w145985 θ ζ.tow889322).Y X) (w791017.Y X) ^ 2 ≤ v670591 sc 4 ^ 2 := by
    rw [v758105]
    exact hsq
  have w579870 := dist_nonneg (x := (w145985 θ ζ.tow889322).Y X) (y := w791017.Y X)
  have he0 : 0 ≤ v670591 sc 4 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  nlinarith

end w920300.w648824
