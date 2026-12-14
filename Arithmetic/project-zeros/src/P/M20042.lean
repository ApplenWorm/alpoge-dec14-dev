module
public import P.M45973
public import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498.w361931
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w665743 w920300.w771498

def w944859 (w809109 w229224 cS : ℕ) (c₁ : ℝ) : ℕ := 10 ^ 6 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1)

structure w487459 (w809109 c : ℕ) (Θ : ℝ) (sc : w816080) (h η : ℝ) (m : ℕ) (M : ℝ) (e e' : ℕ → ℕ) (G : ℕ)
    (N len : ℝ) : Prop where
  w076532 : 10 ^ 9 ≤ Θ
  w487912 : 10 ^ 5000 ≤ sc.T
  w241964 : ∀ n ≤ c, Θ ^ n ≤ sc.T
  w063906 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ
  T_pow : ∀ n ≤ c, sc.T ^ n ≤ h
  w890138 : 0 < η
  w551512 : η ≤ Θ ^ (-(c : ℝ))
  w912930 : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243))
  w313133 : 2 ≤ M
  w219237 : M * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)
  w378180 : (m : ℝ) ^ 2 ≤ Θ
  w880545 : N ≤ 2 * Θ
  w017880 : 0 ≤ len
  w417895 : len ≤ N
  w820742 : 1 ≤ e 0
  w318824 : ∀ s ≤ m, e 0 ≤ e s ∧ e s ≤ e' s
  w938900 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ
  w354613 : (Θ ^ 4) ^ w809109 * Θ ^ 20 ≤ (w320304 w809109 Θ : ℝ)
  w470813 : (w320304 w809109 Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ w809109 * Θ ^ 20)
  w144903 : Θ ^ ((c : ℝ) / 2) ≤ w494796 sc G (w320304 w809109 Θ)
  w449225 : w494796 sc G (w320304 w809109 Θ) ≤ sc.T
  w230822 : 0 ≤ w325261 (w494796 sc G (w320304 w809109 Θ))
  w288759 : w325261 (w494796 sc G (w320304 w809109 Θ)) ≤ Θ ^ (-((c : ℝ) / 10))
  t_eq : (v924429 w809109 h Θ : ℝ) = w171419 h Θ / w320304 w809109 Θ
  w115822 : h / Θ ^ (4 * w809109 + 10) ≤ (v924429 w809109 h Θ : ℝ)
  w318159 : (v924429 w809109 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * w809109 + 10)

theorem w014216 (w809109 c : ℕ) (hc : 10 ^ 6 * (w809109 + 1) ≤ c) {Θ : ℝ} {w : w178017} {sc : w816080} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : w369613 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s)) :
    w487459 w809109 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length := by
  classical
  have env := H.env
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := H.w076532
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (one_le_pow₀ (by norm_num)) hΘ
  have w423507 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos w650868
  have w758833 : (20 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := env.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w798747
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w731313 : Θ ^ c ≤ sc.T := env.w412723
  have w236722 : sc.T ^ c ≤ h := env.w935568
  have w767044 : 0 ≤ h := le_trans (pow_nonneg w404670.le _) w236722
  have hPc : Θ ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact w731313
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have w916902 : ((4 * w809109 + 21 : ℕ) : ℝ) ≤ (c : ℝ) / 2 := by
    have h1 : ((10 ^ 6 * (w809109 + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (0 : ℝ) ≤ w809109 := Nat.cast_nonneg w809109
    push_cast at h1 ⊢
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he0 : 1 ≤ e 0 := by
    have hf := H.floor
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have w390114 : 0 < ((m : ℝ) + 1) * Real.log 5 := mul_pos (by positivity) h5
    have w251034 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg hc0 w154330
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · rw [h0] at hf
      push_cast at hf
      linarith
    · exact h0
  have he'0 : (1 : ℝ) ≤ e' 0 := by rw [H.w265309]; exact_mod_cast he0
  have w304552 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have w969662 : (m : ℝ) ^ 2 ≤ Θ :=
    le_trans (le_mul_of_one_le_right (by positivity) he'0) (H.w938900 0 (Nat.zero_le _))
  have w567478 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ := fun s hs =>
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) w304552) (H.w938900 s hs)
  have hmono : ∀ s ≤ m, e 0 ≤ e s := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ k ih =>
      have hg := H.w938749 k (by omega)
      exact le_trans (ih (by omega)) (by omega)
  have hS : (L.sum : ℝ) ≤ (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) := by
    have h1 : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), e' s :=
      hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => Nat.sub_le _ _))
    exact_mod_cast h1
  have hsum : (m : ℝ) * ((m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ)) ≤ ((m : ℝ) + 1) * Θ := by
    rw [← mul_assoc, Finset.mul_sum]
    calc ∑ s ∈ Finset.range (m + 1), (m : ℝ) * m * e' s
        ≤ ∑ _s ∈ Finset.range (m + 1), Θ := Finset.sum_le_sum fun s hs => by
          have h1 := H.w938900 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          nlinarith
      _ = ((m : ℝ) + 1) * Θ := by simp
  have hX : (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) ≤ 2 * Θ := by
    refine le_of_mul_le_mul_left (hsum.trans ?_) (by linarith : (0 : ℝ) < m)
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) w423507.le]
  have w453616 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * ((m : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w836183 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ := by
    have h1 := H.w406919
    have h2 := H.lo_le
    have h3 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one sc.w620384)
    linarith
  have ho₁ : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243)) := by
    have e1 : o₁ sc = sc.T ^ (-(1 / 243 : ℝ)) := by
      unfold o₁ w648824.v670591; norm_num
    have e2 : Θ ^ (-((c : ℝ) / 243)) = (Θ ^ (c : ℝ)) ^ (-(1 / 243 : ℝ)) := by
      rw [← Real.rpow_mul w423507.le]; congr 1; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hPc (by norm_num)
  have hxe : (Θ ^ 4) ^ w809109 * Θ ^ 20 = Θ ^ (4 * w809109 + 20) := by rw [← pow_mul, ← pow_add]
  have hx1 : (1 : ℝ) ≤ (Θ ^ 4) ^ w809109 * Θ ^ 20 := by rw [hxe]; exact one_le_pow₀ w650868
  have w882635 : (Θ ^ 4) ^ w809109 * Θ ^ 20 ≤ (w320304 w809109 Θ : ℝ) := by unfold w320304; exact Nat.le_ceil _
  have hkle : (w320304 w809109 Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ w809109 * Θ ^ 20) := by
    unfold w320304; exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have w532320 : (0 : ℝ) < w320304 w809109 Θ := lt_of_lt_of_le one_pos (hx1.trans w882635)
  have hA2 : Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) = Θ ^ (c : ℝ) := by
    rw [← Real.rpow_add w423507]; congr 1; ring
  have w093010 : 2 * (w320304 w809109 Θ : ℝ) ≤ Θ ^ ((c : ℝ) / 2) := by
    calc 2 * (w320304 w809109 Θ : ℝ) ≤ 4 * Θ ^ (4 * w809109 + 20) := by rw [← hxe]; linarith
      _ ≤ Θ * Θ ^ (4 * w809109 + 20) := by gcongr; linarith
      _ = Θ ^ ((4 * w809109 + 21 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, show 4 * w809109 + 21 = (4 * w809109      + 20) + 1 by ring, pow_succ]; ring
      _ ≤ Θ ^ ((c : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le          w650868 w916902
  have w513829 : Θ ^ ((c : ℝ) / 2) ≤ w494796 sc G (w320304 w809109 Θ) := by
    unfold w494796
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith)]
      calc Θ ^ ((c : ℝ) / 2) * (2 * (w320304 w809109 Θ : ℝ)) ≤ Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left w093010 (by positivity)
        _ = Θ ^ (c : ℝ) := hA2
        _ ≤ 2 ^ G := H.w919198
    · exact (Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)).trans hPc
  have w632629 : 0 < w494796 sc G (w320304 w809109 Θ) := lt_of_lt_of_le (by positivity) w513829
  have hϖ : w325261 (w494796 sc G (w320304 w809109 Θ)) ≤ Θ ^ (-((c : ℝ) / 10)) := by
    generalize w494796 sc G (w320304 w809109 Θ) = J at w513829 w632629 ⊢
    unfold w325261
    have hs : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt w632629.le
    have hs0 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg J
    have w463900 : Real.log J ≤ 2 * Real.sqrt J := by
      have h1 := Real.log_le_rpow_div w632629.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      linarith [show Real.sqrt J / (1 / 2) = 2 * Real.sqrt J by ring]
    have hsA : Θ ^ ((c : ℝ) / 4) ≤ Real.sqrt J := by
      have h1 := Real.sqrt_le_sqrt w513829
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w423507.le] at h1
      have w033666 : (c : ℝ) / 4 = (c : ℝ) / 2 * (1 / 2) := by ring
      rw [w033666]; exact h1
    have hu0 : 0 ≤ Θ ^ (-((c : ℝ) / 10)) := by positivity
    have hu : (Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4) = Θ ^ ((c : ℝ) / 20) := by
      rw [sq, ← Real.rpow_add w423507, ← Real.rpow_add w423507]; congr 1; ring
    have w739633 : (20 : ℝ) ≤ Θ ^ ((c : ℝ) / 20) := by
      have h1 : (1 : ℝ) ≤ (c : ℝ) / 20 := by
        have := w916902; push_cast at this; linarith
      calc (20 : ℝ) ≤ Θ := w758833
        _ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
        _ ≤ Θ ^ ((c : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le w650868 h1
    have w137697 : 10 * Real.log J ≤ (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by
      calc 10 * Real.log J ≤ 20 * Real.sqrt J := by linarith
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4)) * Real.sqrt J := by
          rw [hu]; exact mul_le_mul_of_nonneg_right w739633 hs0
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Real.sqrt J) * Real.sqrt J := by gcongr
        _ = (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by rw [mul_assoc, hs]
    rw [Real.sqrt_le_left hu0, div_le_iff₀ w632629]
    exact w137697
  have w740422 : 0 ≤ w171419 h Θ := by unfold w171419; positivity
  have ht : (v924429 w809109 h Θ : ℝ) = w171419 h Θ / w320304 w809109 Θ := by
    show (((w171419 h Θ / w320304 w809109 Θ).toNNReal : ℝ≥0) : ℝ) = _
    exact Real.coe_toNNReal _ (div_nonneg w740422 (Nat.cast_nonneg _))
  have hP : (0 : ℝ) < Θ ^ (4 * w809109 + 10) := by positivity
  have hsplit : Θ ^ (4 * w809109 + 20) = Θ ^ (4 * w809109 + 10) * Θ ^ 10 := by ring
  have w256607 : h / Θ ^ (4 * w809109 + 10) ≤ (v924429 w809109 h Θ : ℝ) := by
    rw [ht, div_le_div_iff₀ hP w532320]
    unfold w171419
    calc h * (w320304 w809109 Θ : ℝ) ≤ h * (2 * Θ ^ (4 * w809109 + 20)) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hkle w767044
      _ = 2 * h * Θ ^ 10 * Θ ^ (4 * w809109 + 10) := by rw [hsplit]; ring
  have w669565 : (v924429 w809109 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * w809109 + 10) := by
    rw [ht, div_le_div_iff₀ w532320 hP]
    unfold w171419
    calc 2 * h * Θ ^ 10 * Θ ^ (4 * w809109 + 10) = 2 * h * Θ ^ (4 * w809109 + 20) := by rw [hsplit]; ring
      _ ≤ 2 * h * (w320304 w809109 Θ : ℝ) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left w882635 (by positivity)
  exact
    { w076532 := hΘ
      w487912 := w798747
      w241964 := fun n hn => (pow_le_pow_right₀ w650868 hn).trans w731313
      w063906 := w836183
      T_pow := fun n hn => (pow_le_pow_right₀ w857782 hn).trans w236722
      w890138 := env.w890138
      w551512 := env.w551512
      w912930 := ho₁
      w313133 := by
        rw [hcard]
        nlinarith [mul_nonneg (sub_nonneg.2 w453616) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      w219237 := by
        rw [hcard]
        have h1 := H.w219237
        push_cast at h1
        linarith
      w378180 := w969662
      w880545 := hS.trans hX
      w017880 := Nat.cast_nonneg _
      w417895 := by exact_mod_cast List.length_le_sum_of_one_le L fun i hi => (hL i hi).1
      w820742 := he0
      w318824 := fun s hs => ⟨hmono s hs, H.w174030 s hs⟩
      w938900 := w567478
      w354613 := w882635
      w470813 := hkle
      w144903 := w513829
      w449225 := by unfold w494796; exact min_le_right _ _
      w230822 := by unfold w325261; exact Real.sqrt_nonneg _
      w288759 := hϖ
      t_eq := ht
      w115822 := w256607
      w318159 := w669565 }

end w920300.w771498.w361931
