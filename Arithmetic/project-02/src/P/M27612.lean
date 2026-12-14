import P.M67713

noncomputable section
namespace w439130.w906888.w682013.v992012
open NumberField Module w439130.v896959 w439130.w906888 w439130.w906888.w682013.v992012.w383170

variable {F : Type} [Field F] [NumberField F]

private theorem w530929 : 0 ≤ w836812 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem w036816 : w168457 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [w168457, h]

private theorem w526611 : w168457 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [w168457, h]

private theorem w763970 (x : 𝓞 F) : house (x : F) ≤ Real.exp (w168457 x) := by
  rw [w168457, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem w357141 {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (a : F) ≤ B) :
    w168457 a ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

private theorem w842794 {ι : Type} [Fintype ι] {r : ℕ} (h : Fintype.card ι + 1 ≤ 2 ^ r) :
    ∃ e : Option ι ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option ι ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem w381760 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (2 * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (2 * d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < 2 * d + 1 at h
  omega

theorem w378948 : w883987 := by
  intro hR w184031 w384548 reduced F _ _ n hn
  classical
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  obtain ⟨δ, w321252, w522544, w797538⟩ := w119756 (F := F)
  set Δ : 𝓞 F := δ ^ n ^ 3 with w963605
  have w647932 : Δ ≠ 0 := pow_ne_zero _ w522544
  have w344744 : ∀ t : 𝓞 F, w780992 n (Δ * t) := fun t => w184031 F n δ t w321252
  obtain ⟨k, β, w453312, w962888, w909999, w971392⟩ := w826991 hR reduced n w647932 w344744
  set d := finrank ℚ F with w223204
  set l := w836812 F with hl
  have w308160 : 0 ≤ l := w530929
  set K : ℝ := (d : ℝ) ^ (Nat.clog 2 d + 3) with w423438
  set H : ℝ := max 1 (house (Δ : F)) with hH
  set G : ℝ := 32 * K * Real.exp l * H with hG
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ K := one_le_pow₀ w110546
  have w119855 : 1 ≤ H := le_max_left _ _
  have hE : 1 ≤ Real.exp l := Real.one_le_exp w308160
  have w462138 : 1 ≤ K * Real.exp l * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hE) w119855
  have w417284 : 1 ≤ G := by
    have : G = 32 * (K * Real.exp l * H) := by rw [hG]; ring
    linarith
  have hframe : 16 * d * w640820 F * house (Δ : F) ≤ G := by
    have h3 : (d : ℝ) ^ 3 ≤ K := pow_le_pow_right₀ w110546 (by omega)
    calc 16 * (d : ℝ) * w640820 F * house (Δ : F) = 32 * (d : ℝ) ^ 3 * Real.exp l * house (Δ : F) := by
          rw [w640820]
          ring
      _ ≤ 32 * K * Real.exp l * H :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
            (house_nonneg _) (by positivity)
  obtain ⟨w296653, hbf, w831178⟩ := w384548 F Δ G w647932 hframe
  have w534706 : ∀ i, w780992 n (w296653 i) := fun i => by
    obtain ⟨t, ht⟩ := w831178 i
    rw [ht]
    exact w344744 t
  set x := Real.log (2 * G) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  set r := Nat.clog 2 (2 * d + 1) with hr
  obtain ⟨e, he⟩ := w842794 (ι := Fin d ⊕ Fin k) (r := r) (by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 1)
    have h2 : k ≤ d := w453312
    simp only [Fintype.card_sum, Fintype.card_fin]
    show d + k + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1)
    omega)
  set m : Option (Fin d ⊕ Fin k) → 𝓞 F := fun o => o.elim 1 (Sum.elim w296653 β) with hm
  have w948629 : w780992 n (1 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 1
  have w375789 : w780992 n (0 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 0
  have w437428 : ∀ o, w780992 n (m o) := by
    rintro (_ | i | j)
    · exact w948629
    · exact w534706 i
    · exact w962888 j
  have w324468 : ∀ o, w168457 (m o) ≤ x := by
    rintro (_ | i | j)
    · exact w036816.trans_le hx0
    · exact w357141 (by linarith) (hbf.1 i)
    · refine w357141 (by linarith) ((w909999 j).trans ?_)
      have w966832 : (k : ℝ) ^ (Nat.clog 2 k + 2) ≤ K :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast w453312) _).trans
          (pow_le_pow_right₀ w110546 (by have := Nat.clog_mono_right 2 w453312; omega))
      have h1 : (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp l) ≤ K * (H * Real.exp l) :=
        mul_le_mul w966832 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by linarith)
      have h2 : 0 ≤ K * (H * Real.exp l) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have h3 : 2 * G = 64 * (K * (H * Real.exp l)) := by rw [hG]; ring
      linarith
  have w119380 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
    set B : ℝ := 8 * (d : ℝ) ^ 2 * Real.exp (2 * l) with hB
    have hB1 : 1 ≤ B := by
      have : 1 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ w110546) (Real.one_le_exp (by linarith))
      linarith
    have w887109 : house (δ : F) ≤ B := w797538.trans (by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := by positivity
      linarith)
    have w259649 : house (Δ : F) ≤ B ^ (n ^ 3) := by
      have hc : ((Δ : 𝓞 F) : F) = (δ : F) ^ (n ^ 3) := by rw [w963605]; push_cast; rfl
      rw [hc]
      exact (NumberField.house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) w887109 _)
    have w252779 : H ≤ B ^ (n ^ 3) := max_le (one_le_pow₀ hB1) w259649
    calc Real.log H ≤ Real.log (B ^ (n ^ 3)) := Real.log_le_log (by linarith) w252779
      _ = (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
  refine ⟨⟨r, w381760 d hd, Function.extend e m 0, x, ?_, fun I => ?_, ⟨fun I => ?_, ?_⟩, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact w437428 o
    · rw [Function.extend_apply' _ _ _ h]
      exact w375789
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact w324468 o
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, w526611]
      exact hx0
  · have := v022012 (d := d) hd hn w308160 w119855 w119380
    simpa [w399445] using this
  · intro y z hy hyz hxz
    have hpos : 0 ≤ Real.exp (z + w445411 F - x) := (Real.exp_pos _).le
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨0, by simp, fun _ => rfl, fun I => by simpa using hpos⟩
    obtain ⟨a, ha, w035530⟩ := w470841 w417284 hbf (y : F)
    set rem : 𝓞 F := y - ∑ i, (a i : 𝓞 F) * w296653 i with w118377
    have w568768 : ((rem : 𝓞 F) : F) = (y : F) - ∑ i, (a i : F) * (w296653 i : F) := by
      rw [w118377]
      push_cast
      rfl
    have w380292 : w780992 n rem := by
      have hyL : y ∈ w084437 hR n := hy
      have hs : ∑ i, (a i : 𝓞 F) * w296653 i ∈ w084437 hR n :=
        Submodule.sum_mem _ fun i _ => by
          rw [← zsmul_eq_mul]
          exact Submodule.smul_mem _ _ (show w296653 i ∈ w084437 hR n from w534706 i)
      exact (w084437 hR n).sub_mem hyL hs
    have w093186 : house ((rem : 𝓞 F) : F) ≤ 2 * d * G := w568768 ▸ w035530
    obtain ⟨c', hc', w266330⟩ := w971392 rem w380292
    set cc : Option (Fin d ⊕ Fin k) → ℤ := fun o => o.elim 0 (Sum.elim a c') with hcc
    refine ⟨Function.extend e cc 0, ?_, fun h => absurd h hy0, fun I => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option, Fintype.sum_sum_type]
      · simp only [e.injective.extend_apply]
        change y = ((0 : ℤ) : 𝓞 F) * 1 + (∑ i, (a i : 𝓞 F) * w296653 i + ∑ j, (c' j : 𝓞 F) * β j)
        rw [← hc', w118377]
        ring
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        rcases o with _ | i | j
        · simpa [hcc] using hpos
        · show |(a i : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (ha i).trans (w940816 hd w417284 hxz
            ((w763970 y).trans (Real.exp_le_exp.2 hyz)))
        · show |(c' j : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (w266330 j).trans (w697400 hd w453312 w417284 hxz (house_nonneg _) w093186)
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end w439130.w906888.w682013.v992012
