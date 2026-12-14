module
public import P.M72140
public import P.M57540
public import P.M88703

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w485597 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z : ℝ} {R₀ : ℕ} {Θ w683295 US zc : ℝ} {ε : ℝ},
    v037641 h η β r k₀ → w648824.w841544 sc →
    ∀ s : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    v477383.w142918 w097933 S₁ w480636 → Real.log q ≤ z → w683295 ≤ Real.log q → 1 ≤ z →
    w841399 h * w288658 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) + C * Real.sqrt (w021946 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ → w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10 →
    w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.w514595 sc q ((w914655 α).w321324 h η),
      w623087 s.y (w889322.v361912 fun α => (J α).tow223076.tow889322) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : w386538 Φ β r, w.w514595 sc q' ((w459410 (β := β) h η w914655 x).w321324 h η),
        w623087 (w655082 h q' R₀ (v640107 (β := β) s.y)) (w889322.v361912 fun x => (J' x).tow223076.tow889322)
          ((C * ε + C * w648824.v670591 sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (w021946 β r + 1) * o + C * w480636) * Real.sqrt (Fintype.card (w386538 Φ β r)) + C * (Real.sqrt (w021946 β r + 1) * (o + w480636) + 1 / (w841399 h * w288658 β r) + w648824.v670591 sc 7))

set_option maxHeartbeats 800000 in
theorem w306429 : w485597 := by
  obtain ⟨c₁, C₁, hI⟩ := w308052
  obtain ⟨C₂, hC₂, hL⟩ := w967668.w950939
  refine ⟨max c₁ 2000, 4 * C₂ + max C₁ 0 + 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ w914655 k₀ D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z R₀ Θ w683295 US zc ε
    hN hT s hq w097701 w181890 hz w414705 w922698 hR₀ w939802 hS₁ hD w106278 w166180 J hε J'
  set C : ℝ := 4 * C₂ + max C₁ 0 + 10 with hC
  have w773521 : C₁ ≤ C := by have := le_max_left C₁ 0; linarith
  have w544196 : C₂ ≤ C := by have := le_max_right C₁ 0; linarith
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w570654 := w106278.env
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) w570654.w935568
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have w653026 : (1 : ℝ) ≤ w288658 β r := by rw [hρ]; have := (Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ _); linarith
  have ht : (0 : ℝ) < w841399 h * w288658 β r := mul_pos (by unfold w841399; linarith) (by linarith)
  set t : ℝ≥0 := Real.toNNReal (w841399 h * w288658 β r) with w467053
  have w733085 : (t : ℝ) = w841399 h * w288658 β r := Real.coe_toNNReal _ ht.le
  have w217079 : 0 < t := Real.toNNReal_pos.mpr ht
  have w167635 : w318935 w592841 (0, 1) := ⟨by simp, fun v => by fin_cases v <;> norm_num [w592841]⟩
  obtain ⟨X₀, -, -, w640087, -⟩ := w945056 (w502244.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have w247811 : 0 ≤ ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := le_trans dist_nonneg (hε X₀ w640087)
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := s.rat X₀ w640087
    exact le_trans dist_nonneg hu
  have hδr : 0 ≤ w480636 := le_trans (by have := w181890.w890057; positivity) w181890.w458423
  have hW : (Fintype.card (w386538 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * (w021946 β r + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (w021946 β r + 1)), Fintype.card_fin]; push_cast; ring
  have w405181 : Real.sqrt (Fintype.card (w386538 Φ β r)) =
      Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt (w021946 β r + 1) := by
    rw [hW, Real.sqrt_mul (Nat.cast_nonneg _)]
  have w444073 : 0 ≤ ε * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [w405181, ← mul_assoc]; exact mul_nonneg w247811 (Real.sqrt_nonneg _)
  have hwt : ∀ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ) ≤ 1 := by
    intro l
    have : w398373 β r l ≤ 1 := by
      unfold w398373
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (show w021946 β r - (l : ℕ) + r ≤ w288658 β r by unfold w288658; omega)
    exact_mod_cast this
  have w865760 : Real.sqrt (∑ l : Fin (w021946 β r + 1),
      ((w398373 β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2) ≤
      ε * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨w444073, ?_⟩
    calc ∑ l : Fin (w021946 β r + 1), ((w398373 β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2
        ≤ ∑ _l : Fin (w021946 β r + 1), (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (NNReal.coe_nonneg _) (hwt l))
      _ = (ε * Real.sqrt (Fintype.card (w386538 Φ β r))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hW]
          push_cast; ring
  have hw : w623087 (v640107 (β := β) s.y) (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322))
      (ε * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
    have h0 : w623087 (v640107 (β := β) s.y) (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)) _ :=
      w623087.v663963 _ (w623087.v361912 fun l : Fin (w021946 β r + 1) => w623087.smul (w398373 β r l) hε)
    intro X hX
    exact (h0 X hX).trans w865760
  have w401770 : (w288658 β r : ℝ) ≠ 0 := by linarith
  have w068746 : ∀ i : Fin 3, w623087 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) s.y))
      (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)))
      (ε * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
    intro i
    have h3 := w623087.smul ((w288658 β r : ℝ≥0)⁻¹)
      (v173046.w074270 (q' := fun _ : w386538 Φ β r => q') (some (w592841 i)) (2 * r : ℝ≥0)
        (w623087.smul (w288658 β r : ℝ≥0) hw))
    intro X hX
    refine (h3 X hX).trans (le_of_eq ?_)
    push_cast
    exact inv_mul_cancel_left₀ w401770 _
  set R₀' : ℕ := max R₀ (⌈w841399 h * w288658 β r * sc.G ^ 2⌉₊ + 2) with w546219
  have w266118 : R₀ ≤ R₀' := le_max_left _ _
  have w646872 : 100 ≤ h * sc.T := by nlinarith
  have w688451 : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by have := le_max_right c₁ 2000; omega)) w570654.w919198
  have w005050 : 100 * (h * sc.T) ≤ sc.G :=
    calc 100 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
          mul_le_mul_of_nonneg_right w646872 (by linarith)
      _ = (h * sc.T) ^ 2 := by ring
      _ ≤ sc.G := w688451
  have w417284 : 1 ≤ sc.G := by linarith
  have w076686 : (r : ℝ) ≤ w021946 β r := by
    unfold w021946
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hN.w751549]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have := mul_le_mul_of_nonneg_left hN.w496059 hr0
    linarith
  have w650868 : 1 ≤ Θ := le_trans (by linarith) w106278.w776342
  have w671688 : Θ ≤ sc.T :=
    le_trans (le_self_pow₀ w650868 (by have := le_max_right c₁ 2000; omega)) w570654.w412723
  have w817068 : Θ ^ (2000 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ w650868 (le_max_right c₁ 2000)) w570654.w412723
  have w183414 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ Θ := by linarith
    have e : (1 / 2000 : ℝ) = ((2000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e]
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) w817068 (by positivity)
  have w416815 : 2 * Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := w106278.w883062
    have h2 := w106278.w211571
    have h3 := w106278.w716809
    have h4 := w106278.w687568
    have h5 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
    linarith
  have w832663 : w841399 h * w288658 β r ≤ 5 * (h * sc.T) := by
    rw [hρ]; unfold w841399
    have hx : (w021946 β r : ℝ) + 2 * r ≤ 3 * sc.T := by linarith [w106278.w776342]
    have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ h)
    linarith
  have hR1 : w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [w546219, Nat.cast_max]
    refine le_max_of_le_right ?_
    push_cast
    linarith [Nat.le_ceil (w841399 h * w288658 β r * sc.G ^ 2)]
  have w043364 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [w546219, Nat.cast_max]
    have w394784 : sc.G ≤ sc.G ^ 4 := le_self_pow₀ w417284 (by norm_num)
    refine max_le (by linarith) ?_
    push_cast
    have hx0 : 0 ≤ w841399 h * w288658 β r * sc.G ^ 2 := by positivity
    have := Nat.ceil_lt_add_one hx0
    have ha : w841399 h * w288658 β r ≤ sc.G := by linarith
    have hx1 : w841399 h * w288658 β r * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have w626430 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ w417284 (by norm_num)
    have w919441 : 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have w694113 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have w033666 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  set A : ℝ := R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ with hA
  have hs1 : 0 ≤ Real.sqrt (w021946 β r + 1) := Real.sqrt_nonneg _
  have w146931 : (0 : ℝ) ≤ w021946 β r + 1 := by positivity
  have w590456 : C₂ * w288658 β r * A * (w021946 β r + 1) ≤ S₁ := by
    have hS1 := w181890.w890057
    rcases le_or_gt 0 A with w671926 | w671926
    · have w819175 : 0 ≤ C := by linarith [le_max_right C₁ 0]
      have h2 : 0 ≤ w288658 β r * A * (w021946 β r + 1) := by
        have : (0 : ℝ) ≤ w288658  β r := by linarith
        exact mul_nonneg (mul_nonneg this w671926) w146931
      have := mul_le_mul_of_nonneg_right w544196 h2
      linarith
    · have w475158 : (0 : ℝ) < w288658 β r := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_neg_of_pos_of_neg (mul_pos hC₂       w475158) w671926).le w146931
      linarith
  have w599816 : C₂ * A * (w021946 β r + 1) ≤ (R₀ : ℝ) / (t : ℝ) := by
    rw [w733085, le_div_iff₀ ht]
    have hB : 0 ≤ C * Real.sqrt (w021946 β r + 1) * (o + 1) := by
      have : 0 ≤ C := by linarith
      positivity
    rcases le_or_gt 0 A with w671926 | w671926
    · have h2 : 0 ≤ A * (w021946 β r + 1) := mul_nonneg w671926 w146931
      have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w544196 h2) ht.le
      have w475049 := mul_nonneg ht.le hB
      linarith
    · have k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_neg_of_pos_of_neg hC₂ w671926).le w146931) ht.le
      have : 0 ≤ (R₀ : ℝ) := Nat.cast_nonneg _
      linarith
  have w660186 := fun i => hL (q' := q') hN s.rat ho w181890 hz w922698 w590456 hD w599816 i
  have hc1 : w623087 (w655082 h q' R₀ (v640107 (β := β) s.y)) (w655082 h q' R₀' (v640107 (β := β) s.y))
      (4 * (C₂ * (Real.sqrt (w021946 β r + 1) * (o + w480636))) + 4 / t) :=
    w046047 w073045 w167635 (by norm_num) w217079 w266118 _ w660186
  have w009678 : w623087 (w655082 h q' R₀' (v640107 (β := β) s.y))
      (w655082 h q' R₀' (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)))
      (ε * Real.sqrt (Fintype.card (w386538 Φ β r)) + 2 / t) :=
    w623087.w482450 w073045 w167635 (by norm_num) w217079 R₀' w068746
  have w481189 : w111917 c₁ Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 :=
    { w106278 with
      env := w502244.w579524.mono (le_max_left c₁ 2000) w106278.env
      w832733 := le_rfl
      w983140 := le_rfl
      w690389 := le_rfl
      w270443 := le_rfl
      w715459 := le_rfl }
  have w475934 : sc.T ^ C₁ ≤ (q' : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le w857782 w773521) w097701
  have hUS : Real.log q ≤ US := by
    have h1 := w106278.w883062
    have h2 := w106278.w211571
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    have h4 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
    linarith only [hz, h1, h2, h3, h4]
  have hc3 := hI (Q := q) (Q' := q') (R₀ := R₀') hN w481189 s.w575426 s.w153901 s.w695988 s.w596659 hq w475934
    w414705 hUS w166180 w416815 hR1 w043364 J J'
  intro X hX
  have d1 := hc1 X hX
  have d2 := w009678 X hX
  have d3 := hc3 X hX
  clear hc1 w009678 hc3 w660186 w068746 hw hε hI hL w481189
  have w819175 : 0 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
  have w726358 : 0 ≤ w648824.v670591 sc 7 := by unfold w648824.v670591; positivity
  have w217322 : 0 ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := Real.sqrt_nonneg _
  have w887682 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.w890138.le (Real.sqrt_nonneg _)
  have hinv : 0 < 1 / (w841399 h * w288658 β r) := one_div_pos.mpr ht
  have dt := dist_triangle4 ((w655082 h q' R₀ (v640107 (β := β) s.y)).Y X)
    ((w655082 h q' R₀' (v640107 (β := β) s.y)).Y X)
    ((w655082 h q' R₀' (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322))).Y X)
    ((w889322.v361912 fun x => (J' x).tow223076.tow889322).Y X)
  rw [w733085] at d1 d2
  have w456038 : 4 * (C₂ * (Real.sqrt (w021946 β r + 1) * (o + w480636))) ≤ C * (Real.sqrt (w021946 β r + 1) * (o + w480636)) := by
    have hX : 0 ≤ Real.sqrt (w021946 β r + 1) * (o + w480636) := by positivity
    have h4 : 4 * C₂ ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h4 hX
    linarith only [this]
  have w475049 : C₁ * (1 / (w841399 h * w288658 β r)) + 6 * (1 / (w841399 h * w288658 β r)) ≤ C * (1 / (w841399 h * w288658 β r)) := by
    have w911673 : C₁ + 6 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right w911673 hinv.le
    linarith only [this]
  have w862949 : 4 / (w841399 h * w288658 β r) = 4 * (1 / (w841399 h * w288658 β r)) := by ring
  have w105579 : 2 / (w841399 h * w288658 β r) = 2 * (1 / (w841399 h * w288658 β r)) := by ring
  have w443216 : C₁ / (w841399 h * w288658 β r) = C₁ * (1 / (w841399 h * w288658 β r)) := by ring
  have w303567 : ε * Real.sqrt (Fintype.card (w386538 Φ β r)) ≤ C * ε * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [mul_assoc]
    have w297711 : 1 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right w297711 w444073
    linarith only [this]
  have w824431 : C₁ * w648824.v670591 sc 7 ≤ C * w648824.v670591 sc 7 := mul_le_mul_of_nonneg_right w773521 w726358
  have w353047 : C₁ * η * Real.sqrt (r * Θ) ≤ C * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right w773521 w887682
  have w629055 : 0 ≤ (C * Real.sqrt (w021946 β r + 1) * o + C * w480636) * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    positivity
  have w839076 : (C₁ * w648824.v670591 sc 7 + C₁ * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)) ≤
      (C * w648824.v670591 sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)) :=
    mul_le_mul_of_nonneg_right (by linarith only [w824431, w353047]) w217322
  calc dist _ _ ≤ _ := dt
    _ ≤ _ := add_le_add (add_le_add d1 d2) d3
    _ ≤ _ := by linarith only [w456038, w475049, w303567, w824431, w353047, w629055, w839076, w862949, w105579, w443216, w726358, hinv, w819175, w217322, w444073, w887682, w773521]

end w920300.v468098
