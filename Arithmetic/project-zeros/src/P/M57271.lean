module

public import P.M70871
public import P.M95510
public import P.M03383
public import P.M66960

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem w996518.w532650 {w : w178017 L} {ω : v052466} {S G Θ B e : ℝ} {n g : ℕ} (hreg : w.w913560 ω S G)
    (hg : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (w536155 : Θ ≤ S) {σ : Type} [Fintype σ]
    (w496416 : (2 : ℝ) ^ (g + 1) * Fintype.card (σ × (L ≃ₐ[ℚ] L)) ≤ S)
    {q q₁ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] (hq₁ : ∀ α, q₁ α = q α * ⌈S ^ 20⌉₊ ^ (2 * g))
    (w604799 : w.w323743 ω S n fun i : σ × Fin (2 ^ g) => q i.1) (w716695 : w.w323743 ω S n q₁)
    (w619423 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a)
    (w814100 : ∀ P ∈ ω.S, ∀ i m μ, (a P i m μ : ℝ) ≤ Θ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (w357697 : c₀ ≤ 1)
    (hB : B + g * S ^ 46 ≤ G) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1)
    (h : w996518 w ω S n (fun P i => c₀ • a P i) q₁ B e) :
    w996518 w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
        c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - i.1.2)))
      (fun i => q i.1) ((2 : ℝ) ^ g / Θ * (B + g * S ^ 46)) ((2 : ℝ) ^ g / Θ * (e + 3 * g / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w511562 : (0 : ℝ) < Θ := by linarith
  have w938736 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have w654677 : (0 : ℝ) ≤ c₀ := c₀.2
  have w351714 : (c₀ : ℝ) ≤ 1 := w357697
  set w205606 : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with w039680
  have w346518 : 0 ≤ w205606 := Nat.cast_nonneg _
  have w735844 : ∀ r : ℕ, (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * w205606 := fun r => by
    rw [w039680]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have w044020 : (2 : ℝ) ^ g ≤ S := by
    refine hg.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rwa [Real.rpow_one] at this
  have he1 : e + 3 * g / S ≤ 1 := by
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      nlinarith
  have h3g : (3 * g : ℝ) * S ^ 30 ≤ g * S ^ 46 := by
    have w926276 : 3 * S ^ 30 ≤ S ^ 46 := by
      have w306891 : S ≤ S ^ 16 := le_self_pow₀ hS1 (by norm_num)
      have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
      rw [this]
      nlinarith
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c0, hc0⟩ : ∃ c : ℕ, c = ⌈S ^ 20⌉₊ := ⟨_, rfl⟩
  have w415022 : S ^ 20 ≤ c0 := hc0 ▸ Nat.le_ceil _
  have w360354 : 0 < c0 := hc0 ▸ Nat.ceil_pos.2 (by positivity)
  have w480655 : ∀ α, 0 < q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w759951 : ∀ k α, NeZero (q α * c0 ^ k) := fun k α => ⟨(Nat.mul_pos (w480655 α) (pow_pos w360354 k)).ne'⟩
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w506880 : ∀ k ≤ 2 * g, w.w323743 ω S n fun α => q α * c0 ^ k := fun k hk α => by
    have hlo : q α ≤ q α * c0 ^ k := Nat.le_mul_of_pos_right _ (pow_pos w360354 k)
    have hhi : q α * c0 ^ k ≤ q₁ α := by
      rw [hq₁ α, ← hc0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w360354 hk)
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (w480655 α).trans_le hlo)
      (by exact_mod_cast hhi)) w579870).trans (w716695 α).1, fun P hP => ((w604799 (α, ⟨0, by positivity⟩)).2 P hP).trans ?_⟩
    exact_mod_cast hlo
  have w225218 : ∀ k α, ((q α * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q α * c0 ^ (k + 1) : ℕ) : ℝ) := fun k α => by
    push_cast
    have : (0 : ℝ) ≤ q α * c0 ^ k := by positivity
    calc (q α : ℝ) * c0 ^ k * S ^ 20 ≤ q α * c0 ^ k * c0 := mul_le_mul_of_nonneg_left w415022 this
      _ = q α * c0 ^ (k + 1) := by ring
  have w530747 : ∀ k α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ ((q α * c0 ^ k : ℕ) : ℝ) :=
    fun k α P hP => (w619423 α P hP).trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos w360354 k))
  set A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i => c₀ • a P i with w948971
  set T : ℝ≥0 := c₀ * Θ.toNNReal with hT
  have w017821 : (T : ℝ) ≤ Θ := by
    rw [hT, NNReal.coe_mul, Real.coe_toNNReal _ w423507]
    nlinarith
  have hA : w263960 ω S n A := by
    refine ⟨fun P hP => ⟨fun i => ((ha.1 P hP).1 i).v305283 c₀, fun i m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 := (ha.1 P hP).2 i m μ
    have h0 : (0 : ℝ) ≤ a P i m μ := (a P i m μ).2
    show ((c₀ * a P i m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have w074880 : ∀ P ∈ ω.S, ∀ i m μ, A P i m μ ≤ T := fun P hP i m μ => by
    have : a P i m μ ≤ Θ.toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le w423507]
      exact w814100 P hP i m μ
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have w920414 : ∀ r, r ≤ g → w996518 w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      w721853 (T / 2 ^ r) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1 * c0 ^ (2 * (g - r)))
      (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      let e0 : σ ≃ σ × Fin (2 ^ 0) := ⟨fun α => (α, ⟨0, by norm_num⟩), Prod.fst, fun _ => rfl, fun x =>
        Prod.ext rfl (Fin.ext (by have := x.2.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp))⟩
      have h0 : w996518 w ω S n A (fun α => q (e0 α).1 * c0 ^ (2 * (g - 0))) B e :=
        w381111.w474859 h fun α => by simp [e0, hq₁, hc0]
      have h1 := w381111.w310886 hA e0 (q' := fun i => q i.1 * c0 ^ (2 * (g - 0))) h0
      refine w381111.w588613 (w381111.w688338 h1 fun P hP => ?_) (by simp) (by simp)
      funext ⟨⟨α, k⟩, τ⟩ m μ
      have hk : (k : ℕ) = 0 := by
        have := k.2
        simp only [pow_zero, Nat.lt_one_iff] at this
        exact this
      show A P (α, τ) m μ = w721853 (T / 2 ^ 0) (k : ℕ) (A P (α, τ) m μ)
      simp only [w721853, hk, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
      exact (min_eq_right (w074880 P hP _ m μ)).symm
    | succ r ih =>
      intro hr1
      have w342257 : T / 2 ^ r = 2 * (T / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      have ih' := w381111.w688338 (ih (by omega)) (b := fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
        w721853 (2 * (T / 2 ^ (r + 1))) i.1.2 (A P (i.1.1, i.2) m μ)) fun P _ => by rw [w342257]
      have w208766 : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr1
      have hs : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) = T / 2 ^ r := by
          push_cast
          ring
        rw [h1]
        have : (T : ℝ) / 2 ^ r ≤ T := div_le_self T.2 (one_le_pow₀ (by norm_num))
        linarith
      have hcard : (2 : ℝ) ^ (r + 2) * w205606 ≤ S := by
        have := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show r + 2 ≤ g + 1 by omega)) w346518
        linarith
      have e1 : 2 * (g - r) = (2 * (g - r) - 1) + 1 := by omega
      have e2 : 2 * (g - r) - 1 = 2 * (g - (r + 1)) + 1 := by omega
      have hB' : B + 3 * r * S ^ 30 + S ^ 30 ≤ G := by
        have : (3 * r + 1 : ℝ) * S ^ 30 ≤ 3 * g * S ^ 30 := by
          apply mul_le_mul_of_nonneg_right _ w938736
          linarith
        nlinarith
      have w681963 : e + 3 * r / S + 1 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 1) / S ≤ 3 * g / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 1 / S = e + (3 * r + 1) / S := by ring
        linarith
      have w764905 := w381111.w120216 hreg hA hs hcard (Q₀ := fun α => q α * c0 ^ (2 * (g - r)))
        (Q₁ := fun α => q α * c0 ^ (2 * (g - r) - 1)) (Q₂ := fun α => q α * c0 ^ (2 * (g - (r + 1))))
        (w506880 _ (by omega)) (w506880 _ (by omega)) (w506880 _ (by omega))
        (fun α => by have := w225218 (2 * (g - r) - 1) α; rwa [← e1] at this)
        (fun α => by have := w225218 (2 * (g - (r + 1))) α; rwa [← e2] at this) (w530747 _) hB' w681963 ih'
      refine w381111.w588613 w764905 ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : w996518 w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      w721853 (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1) (B + 3 * g * S ^ 30) (e + 3 * g / S) :=
    w381111.w474859 (w920414 g le_rfl) fun i => by simp
  set cc : ℝ≥0 := ((2 : ℝ) ^ g / Θ).toNNReal with w801675
  have hcc : (cc : ℝ) = 2 ^ g / Θ := Real.coe_toNNReal _ (by positivity)
  have w922408 : (cc : ℝ) ≤ 2 ^ g := by
    rw [hcc]
    exact div_le_self (by positivity) hΘ
  have w759487 : ∀ (j : ℕ) (x : ℝ≥0), cc * w721853 (T / 2 ^ g) j (c₀ * x) =
      c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * x / Θ - j)) := fun j x => by
    rw [hT, mul_div_assoc, w381111.w140960, mul_left_comm, w801675, w466941 w511562 g j x]
  have w823310 : w263960 ω S n fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      w721853 (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).w721853 _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have h1 := NNReal.coe_le_coe.2 (w336322 (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ))
      have h2 : ((T / 2 ^ g : ℝ≥0) : ℝ) ≤ T := by
        push_cast
        exact div_le_self T.2 (one_le_pow₀ (by norm_num))
      linarith
    · rw [w735844]
      have h2 : (2 : ℝ) ^ (g + 1) * w205606 = 2 * (2 ^ g * w205606) := by ring
      have h0 : (0 : ℝ) ≤ 2 ^ g * w205606 := by positivity
      linarith
  have w602928 : w263960 ω S n (cc • fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      w721853 (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).w721853 _ _ |>.v305283 cc, fun i m μ => ?_⟩,
      w823310.2.1, hA.2.2⟩
    show ((cc * w721853 (T / 2 ^ g) i.1.2 (c₀ * a P (i.1.1, i.2) m μ) : ℝ≥0) : ℝ) ≤ S
    rw [w759487]
    have h1 : ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    have h0 : (0 : ℝ) ≤ ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) :=
      NNReal.coe_nonneg _
    rw [NNReal.coe_mul]
    linarith [mul_le_of_le_one_left h0 w351714]
  have hce : (cc : ℝ) * (e + 3 * g / S) ≤ 1 := by
    rw [hcc]
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ g / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ g / Θ ≤ 2 ^ g := div_le_self (by positivity) hΘ
      nlinarith
  have hfin := w381111.w778024 hreg w823310 (by linarith) w602928 (q := fun i : σ × Fin (2 ^ g) => q i.1) w604799
    (fun i => w619423 i.1) (by linarith) he1 hce hH
  refine w381111.w588613 (w381111.w688338 hfin fun P _ => ?_) ?_ ?_
  · funext i m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact w759487 _ _
  · rw [hcc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hcc]

end w920300.v493898
