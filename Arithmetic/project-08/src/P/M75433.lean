module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473
private lemma w789708 (w : FinitePlace ℚ) (z : ℤ) : w (z : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun a b => FinitePlace.add_le w a b)

private lemma w540044 (w : FinitePlace ℚ) {w339267 w426655 R : ℤ}
    (w157548 : ∀ q : ℤ, q ∣ w339267 → q ∣ w426655 → q ∣ R) : w (R : ℚ) ≤ max (w (w339267 : ℚ)) (w (w426655 : ℚ)) := by
  obtain ⟨k, hk⟩ := w157548 _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have hb : ((Int.gcd w339267 w426655 : ℤ) : ℚ) = w339267 * w339267.gcdA w426655 + w426655 * w339267.gcdB w426655 := by
    exact_mod_cast Int.gcd_eq_gcd_ab w339267 w426655
  calc w (R : ℚ) = w ((Int.gcd w339267 w426655 : ℤ) : ℚ) * w (k : ℚ) := by rw [hk, Int.cast_mul, map_mul]
    _ ≤ w ((Int.gcd w339267 w426655 : ℤ) : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left (w789708 w k) (apply_nonneg                 w _)
    _ = w ((w339267 : ℚ) * w339267.gcdA w426655 + w426655 * w339267.gcdB w426655) := by rw [mul_one, hb]
    _ ≤ max (w ((w339267 : ℚ) * w339267.gcdA w426655)) (w ((w426655 : ℚ) * w339267.gcdB w426655)) := FinitePlace.add_le w _ _
    _ ≤ max (w (w339267 : ℚ)) (w (w426655 : ℚ)) := by
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (apply_nonneg w _)           (w789708 w _))
        (mul_le_of_le_one_right (apply_nonneg w _) (w789708                 w _))

private lemma w764785 (w : FinitePlace ℚ) {a b : ℤ} (h : w ((a : ℚ) * b) = 1) :
    w (a : ℚ) = 1 ∧ w (b : ℚ) = 1 := by
  rw [map_mul] at h
  have ha := w789708 w a
  have hb := w789708 w b
  have ha0 := apply_nonneg w (a : ℚ)
  have w055743 := apply_nonneg w (b : ℚ)
  exact ⟨le_antisymm ha (by nlinarith), le_antisymm hb (by nlinarith)⟩

private lemma w402413 (w : FinitePlace ℚ) {a : ℤ} (h : w (a : ℚ) ≠ 1) : w ((a : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun u v => FinitePlace.add_le w u v
  have hlt : w (a : ℚ) < w 1 := by rw [map_one]; exact lt_of_le_of_ne (w789708 w a) h
  rw [hna.add_eq_right_of_lt (map_neg_eq_map w) hlt, map_one]

private lemma w396853 (w : FinitePlace ℚ) {x y w339267 w426655 c R : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (w280543 : x * w339267 + y * w426655 = c) (w157548 : ∀ q : ℤ, q ∣ w339267 → q ∣ w426655 → q ∣ R) :
    ∃ i : Fin 4, ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] i ≠ 0 ∧
      (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      Real.log (w (R : ℚ)) ≤ Real.log (w (![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] i)) := by
  suffices h : ∃ i : Fin 4, (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      w (R : ℚ) ≤ w (![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] i) by
    obtain ⟨i, hu, hle⟩ := h
    have w675626 : 0 < w (R : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hR)
    exact ⟨i, FinitePlace.pos_iff.1 (w675626.trans_le hle), hu, Real.log_le_log w675626 hle⟩
  have hxw : 0 < w (x : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hx)
  have hyw : 0 < w (y : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hy)
  have hx1 := w789708 w x
  have hy1 := w789708 w y
  have hR1 := w789708 w R
  by_cases hc : w (c : ℚ) = 1
  · have hsum : (c : ℚ) = x * w339267 + y * w426655 := by exact_mod_cast w280543.symm
    have hle := FinitePlace.add_le w ((x : ℚ) * w339267)   ((y : ℚ) * w426655)
    rw [← hsum, hc] at hle
    have hX : w ((x : ℚ) * w339267) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (w789708                     w _))
    have hY : w ((y : ℚ) * w426655) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hy1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (w789708                     w _))
    have w313712 : w ((x : ℚ) * w339267) = 1 ∨ w ((y : ℚ)  * w426655) = 1 := by
      by_contra! h
      have := max_lt (lt_of_le_of_ne hX h.1) (lt_of_le_of_ne hY h.2)
      linarith
    rcases w313712 with h | h
    · obtain ⟨hxu, w609280⟩ := w764785                     w h
      by_cases w003997 : w (y : ℚ) = 1
      · refine ⟨1, fun _ => w003997, ?_⟩
        show w (R : ℚ) ≤ w (-(w339267 : ℚ) / y)
        rw [neg_div, map_neg_eq_map, map_div₀, w609280,    w003997, div_one]
        exact hR1
      · have hy' := w402413 w w003997
        refine ⟨3, fun _ => by simpa using hy', ?_⟩
        show w (R : ℚ) ≤ w (-(w339267 : ℚ) / (y + 1))
        rw [neg_div, map_neg_eq_map, map_div₀, w609280,    hy', div_one]
        exact hR1
    · obtain ⟨w003997, w412930⟩ := w764785                 w h
      by_cases hxu : w (x : ℚ) = 1
      · refine ⟨0, fun _ => hxu, ?_⟩
        show w (R : ℚ) ≤ w ((w426655 : ℚ) / x)
        rw [map_div₀, w412930, hxu, div_one]
        exact hR1
      · have hx' := w402413 w hxu
        refine ⟨2, fun _ => by simpa using hx', ?_⟩
        show w (R : ℚ) ≤ w ((w426655 : ℚ) / (x + 1))
        rw [map_div₀, w412930, hx', div_one]
        exact hR1
  · have key := w540044 w w157548
    by_cases hxy : w (w339267 : ℚ) ≤ w (w426655 : ℚ)
    · refine ⟨0, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w ((w426655 : ℚ) / x)
      rw [map_div₀]
      exact (key.trans (max_le hxy le_rfl)).trans (le_div_self (apply_nonneg w _) hxw hx1)
    · refine ⟨1, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w (-(w339267 : ℚ) / y)
      rw [neg_div, map_neg_eq_map, map_div₀]
      exact (key.trans (max_le le_rfl (le_of_not_ge hxy))).trans (le_div_self (apply_nonneg w _) hyw hy1)

private lemma w689517 {n : ℕ} (hn : 1 ≤ n) {x y w339267 w426655 : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (w564680 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(w339267 : ℝ)| |(w426655 : ℝ)|) :
    ∃ i : Fin 4, ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] i ≠ 0 ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B ≤
      Real.log |(((![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] i : ℚ)) : ℝ)| := by
  have hxa : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hya : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have w755455 : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have w167360 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := hxa.trans w755455
  have w646646 : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| := zero_lt_one.trans_le hM1
  have w736210 : (0 : ℝ) ≤ max |(w339267 : ℝ)| |(w426655 : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have w489823 : 0 < B * max |(w339267 : ℝ)| |(w426655 : ℝ)| := zero_lt_one.trans_le ((one_le_pow₀ hM1).trans w564680)
  have hG : (0 : ℝ) < max |(w339267 : ℝ)| |(w426655 : ℝ)| := by
    rcases w736210.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at w489823; exact absurd w489823 (lt_irrefl 0)
  have hB : 0 < B := by
    by_contra! h
    nlinarith
  have w463900 : ((n : ℝ) - 1) * Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      Real.log B + Real.log (max |(w339267 : ℝ)| |(w426655 : ℝ)|) := by
    have h := Real.log_le_log (pow_pos w646646 _) w564680
    rw [Real.log_pow, Real.log_mul hB.ne' hG.ne', Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have main : ∀ t : ℝ, max |(w339267 : ℝ)| |(w426655 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ t →
      ((n : ℝ) - 2) * Real.log (max |(x : ℝ)| |(y : ℝ)|) - Real.log B ≤ Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (div_pos hG w646646) ht
    rw [Real.log_div hG.ne' w646646.ne'] at h1
    linarith
  by_cases h : |(w339267 : ℝ)| ≤ |(w426655 : ℝ)|
  · have hq : max |(w339267 : ℝ)| |(w426655 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |(((w426655 : ℚ) / x : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, max_eq_right h]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hxa) w755455
    refine ⟨0, ?_, main _ hq⟩
    show (w426655 : ℚ) / x ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG w646646))
  · have hq : max |(w339267 : ℝ)| |(w426655 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |((-(w339267 : ℚ) / y : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, abs_neg, max_eq_left (le_of_not_ge h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hya) w167360
    refine ⟨1, ?_, main _ hq⟩
    show -(w339267 : ℚ) / y ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG w646646))

theorem w498073 {n : ℕ} (hn : 1 ≤ n) {x y w339267 w426655 c R : ℤ} {B : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hR : R ≠ 0) (w280543 : x * w339267 + y * w426655 = c) (w157548 : ∀ q : ℤ, q ∣ w339267 → q ∣ w426655 → q ∣ R)
    (w564680 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(w339267 : ℝ)| |(w426655 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ v, ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] (a v) ≠ 0) ∧
      (∀ w, ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] (b w) ≠ 0) ∧
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        w556843 (fun v => ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] (a v))
          (fun w => ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] (b w)) := by
  classical
  obtain ⟨i₀, w049997, hi₀⟩ := w689517 hn hx hy w564680
  choose b hb using fun w : FinitePlace ℚ => w396853 w hx hy hR w280543 w157548
  refine ⟨fun _ => i₀, b, fun _ => w049997, fun w => (hb w).1, fun w hw => (hb w).2.1 hw, ?_⟩
  have w574969 : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have w594416 : ∑ᶠ w : FinitePlace ℚ, Real.log (w (R : ℚ)) = -Real.log |(R : ℝ)| := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 w574969), FinitePlace.prod_eq_inv_abs_norm w574969,
      Algebra.norm_self, MonoidHom.id_apply]
    push_cast
    rw [Real.log_inv]
  have hfin : -Real.log |(R : ℝ)| ≤ ∑ᶠ w : FinitePlace ℚ,
      Real.log (w (![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] (b w))) := by
    rw [← w594416]
    refine finsum_le_finsum ?_ ?_ fun w => (hb w).2.2
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport w574969) fun w hw => ?_
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      exact fun h => hw (by rw [h, Real.log_one])
    · have hS : ∀ i : Fin 4, (Function.support fun w : FinitePlace ℚ =>
          Real.log (w (![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] i))).Finite := by
        intro i
        by_cases h0 : ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] i = 0
        · simp [h0]
        · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
          simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
          exact fun h => hw (by rw [h, Real.log_one])
      exact (Set.finite_iUnion hS).subset fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have w098827 : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [w556843, Fintype.sum_unique, w098827, Module.finrank_self, Nat.cast_one, one_mul, div_one,
    Rat.infinitePlace_apply]
  dsimp only
  rw [Rat.cast_abs]
  linarith

theorem w482335 {n : ℕ} (hn : 1 ≤ n) {x y w339267 w426655 c R : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (w280543 : x * w339267 + y * w426655 = c) (w157548 : ∀ q : ℤ, q ∣ w339267 → q ∣ w426655 → q ∣ R)
    (w564680 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(w339267 : ℝ)| |(w426655 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        w556843 (fun v => ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] (a v))
          (fun w => ![(w426655 : ℚ) / x, -w339267 / y, w426655 / (x + 1), -w339267 / (y + 1)] (b w)) := by
  obtain ⟨a, b, -, -, h⟩ := w498073 hn hx hy hR w280543 w157548 w564680
  exact ⟨a, b, h⟩
end w387988.Integral
