module

public import P.M71440
public import P.M06661
public import P.M04769
public import P.M93831
public import P.M48366
public import P.M49644
public import P.M47732
public import P.M76418
public import P.M43346
public import P.M67974
public import P.M25532

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335.w202097

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

theorem w803869 : ∀ c₀ : ℕ, ∃ w269188 : ℕ, ∀ w176945 : ℝ, 0 < w176945 → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce →
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (sc : w816080) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → sc.n = n → v274379 c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → w875043 η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ w176945 * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    (0 ≤ o + sc.T ^ (-(19 / 20 : ℝ)) ∧ o + sc.T ^ (-(19 / 20 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + w648824.v670591 sc 5 ∧ 2 * ε + w648824.v670591 sc 5 ≤ 1 ∧ 0 ≤ 2 * δ + w648824.v670591 sc 5 ∧ N * D ≤ h * sc.T) ∧
      (1 ≤ (Θ ^ 5 * Real.sqrt N) ∧ (Θ ^ 5 * Real.sqrt N) ≤ sc.T ∧ 0 ≤ (N * D + h) ∧ (N * D + h) ≤ h * sc.T ∧ 0 ≤ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ (2 * ε + w648824.v670591 sc 5 + w648824.v670591 sc 6) ∧ (2 * ε + w648824.v670591 sc 5 + w648824.v670591 sc 6) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      (N * D + h) - N * ∑ i : σ₀, w942090 sc.n ((w189047.w225257 (g (Sum.inr i))).w321324 h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + w648824.v670591 sc 5 + w648824.v670591 sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * ∑ i : σ₀, w942090 sc.n ((w189047.w225257 (g (Sum.inr i))).w321324 h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + w648824.v670591 sc 5 + w648824.v670591 sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) + sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N * D - N * h * (∑ i : σ₀, w189047.wt (w189047.w225257 (g (Sum.inr i))) η m 0 (w355499 η)) * (side * Real.log 2) +
          C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N ∧
      (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      ((2 * ε + w648824.v670591 sc 5 + w648824.v670591 sc 6) + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) ≤
        (C * ε + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      (2 * δ + w648824.v670591 sc 5 + w648824.v670591 sc 6) * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N)) ≤
        (C * δ + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T ∧
      0 ≤ (side * Real.log 2) ∧ 0 ≤ Real.log sc.T := by
  intro c₀
  refine ⟨0, fun w176945 hKc => ⟨70 + 2 * Real.sqrt w176945, by linarith [Real.sqrt_nonneg w176945], fun ce _ =>
    ⟨max (2 * c₀ + 1) (max 20000 ⌈1000 * Real.sqrt w176945⌉₊), fun c hc => ?_⟩⟩⟩
  intro Θ B x sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hSE hsn w962639 w916902 hmn w054873 hgm w315479 w346551 w690640 w906441
    w910240 w741803 hD w393929 hε0 w316566 w116903 w122121 hδ w721042 w315701
  subst hsn
  have w589096 : 20000 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc₀ : 2 * c₀ + 1 ≤ c := (le_max_left _ _).trans hc
  have w982931 : 1000 * Real.sqrt w176945 ≤ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hΘ := w962639.ge
  have w671688 := w962639.pow_le
  have w458178 := w962639.w910063
  have w879478 : (100 : ℝ) ^ c ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hΘ c).trans w671688
  have w857782 : 1 ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans w879478
  have w404670 : 0 < sc.T := by linarith
  have hh := hSE.w712866
  have w420040 : 1 ≤ h := (one_le_pow₀ w857782).trans hh
  have w272055 : Real.log sc.T ≤ Θ := by
    refine le_trans (Real.log_le_log w404670 ?_) w962639.hT
    nlinarith
  have hx : 1 < x := by
    by_contra hx
    push_neg at hx
    have h1 : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx)
    have := hSE.w804391
    have := w962639.w917391
    omega
  have w254762 : x ≤ sc.T ^ (1 / (c : ℝ)) := by
    have hc0 : c ≠ 0 := by omega
    calc x = (x ^ c) ^ (1 / (c : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast (by linarith) hc0]
      _ ≤ sc.T ^ (1 / (c : ℝ)) := Real.rpow_le_rpow (by positivity) hSE.w487912 (by positivity)
  have w517172 : (sc.n : ℝ) ≤ 2 * sc.T ^ (1 / (c : ℝ)) := by
    have h1 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hSE.w804391
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set z : ℝ := (side : ℝ) * Real.log 2 with hz
  have w586371 : 1 ≤ side := by
    by_contra hs
    have w333658 : z = 0 := by rw [hz, show side = 0 by omega]; simp
    rw [w333658, Real.zero_rpow (by norm_num)] at w741803
    linarith
  have w922698 : Real.log 2 ≤ z := by
    rw [hz]
    exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by exact_mod_cast w586371)
  have w333658 : 0 ≤ z := (Real.log_nonneg (by norm_num)).trans w922698
  have hM1 : 1 ≤ (Fintype.card (σ₁ ⊕ σ₀) : ℝ) := by
    have : 0 < Fintype.card (σ₁ ⊕ σ₀) := Fintype.card_pos
    exact_mod_cast this
  have hM₁ : 1 ≤ (Fintype.card σ₁ : ℝ) := by
    have : 0 < Fintype.card σ₁ := Fintype.card_pos
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ (by linarith)).trans w346551
  set S : ℝ := ∑ i : σ₀, w189047.wt (w189047.w225257 (g (Sum.inr i))) η m 0 (w355499 η) with w677583
  have hwt : ∀ i : σ₀, 0 ≤ w189047.wt (w189047.w225257 (g (Sum.inr i))) η m 0 (w355499 η) ∧
      w189047.wt (w189047.w225257 (g (Sum.inr i))) η m 0 (w355499 η) ≤ m := fun i =>
    w920300.v468098.w167928.w574082 w458178 (w962639.w536597.trans (by norm_num)) fun j k => by
      simp only [w189047.w225257]; split_ifs <;> norm_num
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hwt i).1
  have hSM : S ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
    calc S ≤ ∑ _i : σ₀, (m : ℝ) := Finset.sum_le_sum fun i _ => (hwt i).2
      _ = Fintype.card σ₀ * m := by simp
      _ ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
          have h1 : Fintype.card σ₀ ≤ Fintype.card (σ₁ ⊕ σ₀) := by rw [Fintype.card_sum]; omega
          have h2 : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
          exact mul_le_mul (by exact_mod_cast h1) h2 (by positivity) (by positivity)
  have w532384 : ∑ i : σ₀, w942090 sc.n ((w189047.w225257 (g (Sum.inr i))).w321324 h η) = h * S := by
    rw [w677583, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => w920300.v468098.w167928.w196293 (by linarith) w458178 hmn
      (w726423 w458178 (hgm _) (w054873 _))
  have w239942 : Real.log ((2 ^ side : ℕ) : ℝ) = z := by
    rw [hz, Nat.cast_pow, Real.log_pow]; norm_num
  have w667311 : Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) = 5 * sc.n * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have w491648 : Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) = z + 2 * sc.n * Real.log 2 := by
    rw [hz, Nat.cast_pow, Real.log_pow]; push_cast; ring
  have w362888 : (((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ)) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    push_cast; ring
  have w259869 : ((Fintype.card (σ₁ × Fin N) : ℕ) : ℝ) = (Fintype.card σ₁ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w248873 : ((Fintype.card ((σ₁ ⊕ σ₀) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [w239942, w667311, w491648, ← Finset.sum_mul, w532384, w362888, w259869, w248873]
  simp only [w648824.v670591]
  have w282952 := w803186.w257529 (n := sc.n) (M := Fintype.card (σ₁ ⊕ σ₀)) w589096 w879478 hΘ w671688 hh hN1 w690640
    w962639.names w272055 w906441 w517172 hD w393929 hε0 w316566 w116903 w122121 hδ w721042
  have PB := w803186.w545647 (c₀ := c₀) (M := Fintype.card (σ₁ ⊕ σ₀)) (C := 70 + 2 * Real.sqrt w176945)
    w589096 hc₀ w879478 hΘ w671688 hh hN1 w690640 hM1 w962639.names w922698 w906441 w517172 w916902 hD w393929 hε0 w316566 hS0 hSM
    (by linarith [Real.sqrt_nonneg w176945])
  have w516496 := w803186.w249020 (M := Fintype.card (σ₁ ⊕ σ₀)) (M₁ := Fintype.card σ₁)
    (C := 70 + 2 * Real.sqrt w176945) w589096 w879478 hΘ w671688 hN1 w962639.names hM₁ hKc w315479 w272055 hε0 hδ
    (by linarith [Real.sqrt_nonneg w176945]) (by linarith [Real.sqrt_nonneg w176945]) w982931
  exact ⟨w282952.1, w282952.2.1, w282952.2.2.1, w282952.2.2.2.1, PB.1, PB.2, w516496.1, w282952.2.2.2.2.1, w516496.2.1, w516496.2.2,
    w282952.2.2.2.2.2.1, w333658, w282952.2.2.2.2.2.2⟩

end w920300.v599355.w134335.w202097
