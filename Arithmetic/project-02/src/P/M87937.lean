import P.M76444

noncomputable section

namespace w439130.w893729.v425721

open Filter
open scoped NNReal Classical

namespace w143173

theorem v871498 (hInt : Integral) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {S T : Finset K} (hD : v441415 S T) {s t₀ : K} (hs : s ∈ S) (ht₀ : t₀ ≠ 0) :
    IsIntegral (Algebra.adjoin ℚ ((T.image (· / t₀) : Finset K) : Set K)) (s / t₀) := by
  apply hInt
  intro β hβ hT
  obtain ⟨t, htT, hst⟩ := hD β hβ s hs
  have h1 : β (t / t₀) ≤ 1 := hT _ (Finset.mem_image_of_mem _ htT)
  have w814361 : 0 < β t₀ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr ht₀)
  rw [map_div₀] at h1 ⊢
  exact (div_le_one₀ w814361).mpr (hst.trans ((div_le_one₀ w814361).mp h1))

theorem w034592 {K : Type} [Field K] [CharZero K] {S T : Finset K} (hD : v441415 S T)
    (hT : ∀ t ∈ T, t = 0) : ∀ s ∈ S, s = 0 := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hD 1 (fun n hn => Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr hn)) s hs
  rw [hT t ht, map_zero] at hst
  by_contra h
  rw [Valuation.one_apply_of_ne_zero h] at hst
  exact one_ne_zero (le_antisymm hst bot_le)

end w143173

open w143173 in
theorem w583836 : w748449 := by
  intro hSup hInt w259668 K _ _ _ S T hD
  by_cases hT : ∃ t ∈ T, t ≠ 0
  · obtain ⟨t₁, w437193, ht₁⟩ := hT
    set T₀ := T.filter (· ≠ 0) with hT₀
    have key : ∀ p : S × T₀, ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : v359570 K in gen K,
        (∀ a ∈ T.image (· / p.2.1), τ.v (τ.φ a) ≤ 1) →
        τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ L ∧
          (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ 1) :=
      fun p => w259668 K _ _ (v871498 hInt hD p.1.2 (Finset.mem_filter.mp p.2.2).2)
    choose M L hM w000881 using key
    have w245137 : ∏ p, M p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hM p
    refine ⟨∏ p, M p, (∏ p, M p) * ∏ p, (L p + 1), w245137,
      mul_ne_zero w245137 (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero _), ?_⟩
    have w041899 : ∀ᶠ τ : v359570 K in gen K, ∀ q : T × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => w142993.v964276 _ _
    have w153058 : ∀ᶠ τ : v359570 K in gen K, ∀ q : S × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => w142993.v964276 _ _
    filter_upwards [eventually_all.mpr w000881, w041899, w153058, w142993.v665726, (hSup K T T).2]
      with τ hτ w951511 w438600 h0 hpos
    have w294159 := (hSup K T T).1 τ
    obtain ⟨a, w404379, ha⟩ := w294159.2.2.2.2 ⟨t₁, w437193⟩
    have w677598 : 0 < τ.v479243 T := hpos.2.mpr ⟨t₁, w437193, ht₁⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [h0, map_zero] at ha
      linarith
    have w327530 : a ∈ T₀ := Finset.mem_filter.mpr ⟨w404379, ha0⟩
    have w313712 : ∀ s : S, τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤
        (((∏ p, M p) * ∏ p, (L p + 1) : ℕ) : ℝ) * τ.v479243 T ∧
        (IsNonarchimedean τ.v → τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤ τ.v479243 T) := by
      intro s
      have w402172 : ∀ b ∈ T.image (· / a), τ.v (τ.φ b) ≤ 1 := by
        intro b hb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        have := w951511 (⟨t, ht⟩, ⟨a, w327530⟩)
        simp only at this
        rw [this, map_div₀, ← ha]
        exact div_le_one_of_le₀ (w294159.2.2.1 t ht) w677598.le
      have hp := hτ (s, ⟨a, w327530⟩) w402172
      have hq := w438600 (s, ⟨a, w327530⟩)
      simp only at hp hq
      rw [hq, map_div₀, ← ha, ← mul_div_assoc, div_le_iff₀ w677598, div_le_iff₀ w677598, one_mul] at hp
      obtain ⟨hX1, hX2⟩ := hp
      set p : S × T₀ := (s, ⟨a, w327530⟩)
      have hsplit := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ p)
      set R := ∏ x ∈ Finset.univ.erase p, M x
      rw [← hsplit]
      push_cast
      rw [map_mul, mul_comm (τ.v (M p : τ.k)), mul_assoc]
      have w966046 : 0 ≤ τ.v (M p : τ.k) * τ.v (τ.φ s) := by positivity
      have w221876 : 0 ≤ τ.v (R : τ.k) := by positivity
      refine ⟨?_, fun hna => ?_⟩
      · have w551013 : τ.v (R : τ.k) ≤ R := τ.v.apply_nat_le_self R
        have hMp : (1 : ℝ) ≤ M p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hM p)
        have hLp : (L p : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by
          have h := Finset.single_le_prod (f := fun q => L q + 1) (s := Finset.univ)
            (fun q _ => Nat.le_add_left 1 (L q)) (Finset.mem_univ p)
          have h' : ((L p + 1 : ℕ) : ℝ) ≤ ((∏ q, (L q + 1) : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'
          linarith
        have hR1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        have hP0 : (0 : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by positivity
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s))
            ≤ R * (L p * τ.v479243 T) := mul_le_mul w551013 hX1 w966046 hR1
          _ ≤ (M p * R) * ((∏ q, ((L q : ℝ) + 1)) * τ.v479243 T) := by
            apply mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hLp w677598.le)
              (mul_nonneg (Nat.cast_nonneg _) w677598.le) (by positivity)
          _ = _ := by ring
      · have hR1 : τ.v (R : τ.k) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s)) ≤ 1 * τ.v479243 T :=
              mul_le_mul hR1 (hX2 hna) w966046 zero_le_one
          _ = τ.v479243 T := one_mul _
    rcases S.eq_empty_or_nonempty with w634621 | w713276
    · have hS0 : τ.v479243 S = 0 := by subst w634621; simp [v359570.v479243]
      rw [hS0, mul_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) w294159.1, fun _ => w294159.1⟩
    · obtain ⟨s, hs, he⟩ := ((hSup K S T).1 τ).2.2.2.2 w713276
      rw [he]
      exact w313712 ⟨s, hs⟩
  · push Not at hT
    have hS := w034592 hD hT
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    filter_upwards [w142993.v665726] with τ h0
    have hS0 : τ.v479243 S = 0 := by
      rcases S.eq_empty_or_nonempty with rfl | w713276
      · simp [v359570.v479243]
      · obtain ⟨a, ha, he⟩ := ((hSup K S T).1 τ).2.2.2.2 w713276
        rw [he, hS a ha, h0, map_zero]
    have w404670 := ((hSup K T T).1 τ).1
    rw [hS0]
    exact ⟨by simpa using w404670, fun _ => by simpa using w404670⟩

end w439130.w893729.v425721
