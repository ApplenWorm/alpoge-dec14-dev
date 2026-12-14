import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

theorem w696378 (p : ℂ[X]) (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    ‖(taylor c p).coeff j‖ * ρ ^ j ≤ w290733 (fun z : ℂ => ‖z‖) p c ρ := by
  show ‖(taylor c p).coeff j‖ * ρ ^ j ≤ ⨆ k, ‖(taylor c p).coeff k‖ * ρ ^ k
  refine le_ciSup (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k) ?_ j
  refine ⟨∑ k ∈ Finset.range ((taylor c p).natDegree + 1), ‖(taylor c p).coeff k‖ * ρ ^ k, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ (taylor c p).natDegree
  · exact Finset.single_le_sum (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k)
      (fun k _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · simp only [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hk), norm_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ => by positivity

theorem w142162 {ι : Type*} (S : Finset ι) (d : ι → ℝ) {d0 ρ : ℝ} (w579870 : 0 < d0)
    (hρ : 0 ≤ ρ) (hP : ∀ l ∈ S, d l ≤ ρ → d l ≤ d0) (w683593 : ∀ l ∈ S, ¬ d l ≤ ρ → d0 ≤ d l) :
    (∏ l ∈ S, max d0 (d l)) * (ρ / d0) ^ (S.filter fun l => d l ≤ ρ).card ≤
      ∏ l ∈ S, max ρ (d l) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro l _
    have h0 : 0 ≤ max d0 (d l) := le_max_of_le_left w579870.le
    split_ifs
    · exact mul_nonneg h0 (div_nonneg hρ w579870.le)
    · rw [mul_one]; exact h0
  · intro l hl
    split_ifs with h
    · rw [max_eq_left (hP l hl h), mul_div_cancel₀ _ w579870.ne']
      exact le_max_left _ _
    · rw [mul_one, max_eq_right (w683593 l hl h)]
      exact le_max_right _ _

theorem w989359 {ι : Type*} (S : Finset ι) (d : ι → ℝ) (m j : ℕ) {c A r R ρ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hd : ∀ l ∈ S, r ≤ d l ∧ d l ≤ R) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hj : 1 ≤ j) (w839087 : j ≤ (S.card - 1) * m)
    (w833363 : ∀ w702372 ∈ S, c * d w702372 ^ j ≤ A * (∏ l ∈ S, max (d w702372) (d l)) ^ m) :
    c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (S.filter fun l => d l ≤ ρ).card = n := ⟨_, rfl⟩
  have hPi : 0 ≤ (∏ l ∈ S, max ρ (d l)) ^ m :=
    pow_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left hρ.le) m
  have core : ∀ w702372 ∈ S, (∀ l ∈ S, d l ≤ ρ → d l ≤ d w702372) → (∀ l ∈ S, ¬ d l ≤ ρ → d w702372 ≤ d l) →
      c * d w702372 ^ j * (ρ / d w702372) ^ (m * n) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
    intro w702372 w308160 hP w683593
    have w579870 : 0 < d w702372 := hr.trans_le (hd w702372 w308160).1
    have key := w142162 S d w579870 hρ.le hP w683593
    rw [hn] at key
    have h1 : 0 ≤ (ρ / d w702372) ^ (m * n) := by positivity
    calc c * d w702372 ^ j * (ρ / d w702372) ^ (m * n)
        ≤ A * (∏ l ∈ S, max (d w702372) (d l)) ^ m * (ρ / d w702372) ^ (m * n) :=
          mul_le_mul_of_nonneg_right (w833363 w702372 w308160) h1
      _ = A * ((∏ l ∈ S, max (d w702372) (d l)) * (ρ / d w702372) ^ n) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm n m, mul_assoc]
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
          apply mul_le_mul_of_nonneg_left _ hA
          apply pow_le_pow_left₀ _ key
          exact mul_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left w579870.le)
            (by positivity)
  have hsplit : ∀ w702372 : ι, d w702372 ≠ 0 → ρ ^ j = d w702372 ^ j * (ρ / d w702372) ^ j := fun w702372 h => by
    rw [← mul_pow, mul_div_cancel₀ _ h]
  have hcard : 1 ≤ (S.card - 1) * m := hj.trans w839087
  have w448920 : m * n ≤ j → ∃ l ∈ S, ρ < d l := by
    intro h
    by_contra hno
    have w670016 : ∀ l ∈ S, d l ≤ ρ := fun l hl => not_lt.1 fun h' => hno ⟨l, hl, h'⟩
    have w264725 : (S.filter fun l => d l ≤ ρ) = S := Finset.filter_true_of_mem w670016
    rw [w264725] at hn
    have hk : S.card - 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcard; omega
    have hk' : S.card = (S.card - 1) + 1 := by omega
    rw [← hn, hk'] at h
    have h2 := h.trans w839087
    nlinarith
  rcases lt_or_ge (m * n) j with hlt | w112245
  ·
    obtain ⟨l1, w239942, w751966⟩ := w448920 hlt.le
    have hG : (S.filter fun l => ρ < d l).Nonempty := ⟨l1, Finset.mem_filter.2 ⟨w239942, w751966⟩⟩
    obtain ⟨w702372, w893038, w159613⟩ := Finset.exists_min_image _ d hG
    rw [Finset.mem_filter] at w893038
    have w579870 : 0 < d w702372 := hρ.trans w893038.2
    have hc0 := core w702372 w893038.1 (fun l _ h => h.trans w893038.2.le)
      (fun l hl h => w159613 l (Finset.mem_filter.2 ⟨hl, not_le.1 h⟩))
    have w846707 : 0 ≤ ρ / d w702372 := by positivity
    have w038255 : ρ / d w702372 ≤ 1 := div_le_one_of_le₀ w893038.2.le w579870.le
    have hR := (hd w702372 w893038.1).2
    have hM : ρ / d w702372 ≤ min 1 (min (ρ / r) (R / ρ)) :=
      le_min w038255 (le_min (div_le_div_of_nonneg_left hρ.le hr (hd w702372 w893038.1).1)
        ((div_le_div_iff₀ w579870 hρ).2 (by nlinarith [w893038.2, hR, hρ, w579870])))
    calc c * ρ ^ j = c * d w702372 ^ j * (ρ / d w702372) ^ j := by rw [hsplit w702372 w579870.ne', mul_assoc]
      _ ≤ c * d w702372 ^ j * ((ρ / d w702372) ^ (m * n) * (ρ / d w702372)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← pow_succ]
          exact pow_le_pow_of_le_one w846707 w038255 hlt
      _ = c * d w702372 ^ j * (ρ / d w702372) ^ (m * n) * (ρ / d w702372) := by ring
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (ρ / d w702372) := mul_le_mul_of_nonneg_right hc0 w846707
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ /          r) (R / ρ)) :=
          mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi)
  ·
    have w933724 : (S.filter fun l => d l ≤ ρ).Nonempty := by
      rw [← Finset.card_pos, hn]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at w112245; omega
      · exact h0
    obtain ⟨w702372, w456530, hmax⟩ := Finset.exists_max_image _ d w933724
    have w308160 := Finset.mem_filter.1 w456530
    have w579870 : 0 < d w702372 := hr.trans_le (hd w702372 w308160.1).1
    have hc0 := core w702372 w308160.1 (fun l hl h => hmax l (Finset.mem_filter.2 ⟨hl, h⟩))
      (fun l _ h => w308160.2.trans (le_of_not_ge h))
    have w038255 : 1 ≤ ρ / d w702372 := (one_le_div₀ w579870).2 w308160.2
    have hrd := (hd w702372 w308160.1).1
    rcases eq_or_lt_of_le w112245 with heq | hgt
    ·
      obtain ⟨l1, w239942, w751966⟩ := w448920 heq.ge
      have hM : min 1 (min (ρ / r) (R / ρ)) = 1 :=
        min_eq_left (le_min ((one_le_div₀ hr).2 (hrd.trans w308160.2))
          ((one_le_div₀ hρ).2 (w751966.le.trans (hd l1 w239942).2)))
      calc c * ρ ^ j = c * d w702372 ^ j * (ρ / d w702372) ^ (m * n) := by
            rw [hsplit w702372 w579870.ne', mul_assoc, heq]
        _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
        _ = A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
            rw [hM, mul_one]
    ·
      have hM : d w702372 / ρ ≤ min 1 (min (ρ / r) (R / ρ)) :=
        le_min (div_le_one_of_le₀ w308160.2 hρ.le)
          (le_min ((div_le_div_iff₀ hρ hr).2 (by nlinarith [w308160.2, hrd, hr, hρ]))
            (div_le_div_of_nonneg_right (hd w702372 w308160.1).2 hρ.le))
      have w846707 : 0 < ρ / d w702372 := by positivity
      have h2 : c * ρ ^ j * (ρ / d w702372) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
        calc c * ρ ^ j * (ρ / d w702372) = c * d w702372 ^ j * (ρ / d w702372) ^ (j + 1) := by
              rw [hsplit w702372 w579870.ne', pow_succ]; ring
          _ ≤ c * d w702372 ^ j * (ρ / d w702372) ^ (m * n) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w038255 hgt) (by positivity)
          _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
      have h3 : c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (d w702372 / ρ) := by
        rw [← inv_div, ← div_eq_mul_inv, le_div_iff₀ w846707]
        exact h2
      exact h3.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi))

theorem w205530 : w939165 := by
  intro s m b p A r R T i hs hm w626069 w795580 hpi w833363 w752278
  have hr : 0 < r := w626069.1
  obtain ⟨w271445, hj0⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  have hd : ∀ l ∈ Finset.univ.erase i, r ≤ ‖b i - b l‖ ∧ ‖b i - b l‖ ≤ R :=
    fun l hl => w626069.2 i l (Finset.ne_of_mem_erase hl)
  have w810763 : w271445 ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩
  have hrR : r ≤ R := (hd w271445 w810763).1.trans (hd w271445 w810763).2
  have w542434 : ∀ w702372 ∈ Finset.univ.erase i, ∀ k : ℕ,
      ‖(taylor (b i) p).coeff k‖ * ‖b i - b w702372‖ ^ k ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖b i - b w702372‖ ‖b i - b l‖) ^ m := by
    intro w702372 w308160 k
    have h := w833363 i w702372 (Finset.ne_of_mem_erase w308160)
    simp only [one_mul] at h
    exact (w696378 p (b i) (norm_nonneg _) k).trans h
  have hA : 0 ≤ A := by
    have h := w542434 w271445 w810763 0
    have hP : 0 < (∏ l ∈ Finset.univ.erase i, max ‖b i - b w271445‖ ‖b i - b l‖) ^ m :=
      pow_pos (Finset.prod_pos fun l _ => lt_max_of_lt_left (hr.trans_le (hd w271445 w810763).1)) m
    by_contra hneg
    have h2 := mul_neg_of_neg_of_pos (not_le.1 hneg) hP
    have h3 : 0 ≤ ‖(taylor (b i) p).coeff 0‖ * ‖b i - b w271445‖ ^ 0 := by positivity
    linarith
  have w196661 : 0 ≤ min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    le_min zero_le_one (le_min (by positivity) (div_nonneg (hr.le.trans hrR) (norm_nonneg _)))
  have w728137 : (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m ≤
      2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
    have h1 : ∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖ ≤
        ∏ l ∈ Finset.univ.erase i, (2 * ‖T - b l‖) := by
      apply Finset.prod_le_prod₀ (fun l _ => le_max_of_le_left (norm_nonneg _))
      intro l _
      have h := w752278 l
      have h' : ‖b i - b l‖ ≤ ‖b i - T‖ + ‖T - b l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (b i) T] at h'
      exact max_le (by linarith [norm_nonneg (T - b l)]) (by linarith)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have h2 : (2 : ℝ) ^ (Finset.univ.erase i).card ≤ 2 ^ s := by
      apply pow_le_pow_right₀ one_le_two
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have w623298 : 0 ≤ ∏ l ∈ Finset.univ.erase i, ‖T - b l‖ :=
      Finset.prod_nonneg fun l _ => by positivity
    calc (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m
        ≤ (2 ^ s * ∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          apply pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => le_max_of_le_left (norm_nonneg _))
          exact h1.trans (mul_le_mul_of_nonneg_right h2 w623298)
      _ = 2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          rw [mul_pow, ← pow_mul]
  have w596486 : 0 ≤ (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    have : 0 ≤ (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m :=
      pow_nonneg (Finset.prod_nonneg fun l _ => by positivity) m
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) this) w196661
  rcases eq_or_lt_of_le (norm_nonneg (T - b i)) with h0 | hρ
  · have hT : T = b i := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    have : ‖p.eval T‖ = 0 := by rw [hT, hpi, norm_zero]
    rw [this]
    exact w596486
  have w577688 : (taylor (b i) p).natDegree ≤ (s - 2) * m := by
    rw [Polynomial.natDegree_taylor]; exact w795580
  have heval : p.eval T = (taylor (b i) p).eval (T - b i) := by
    rw [Polynomial.taylor_eval, sub_add_cancel]
  have hB : 0 ≤ A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    mul_nonneg (mul_nonneg hA (pow_nonneg (Finset.prod_nonneg fun l _ =>
      le_max_of_le_left (norm_nonneg _)) m)) w196661
  have w220495 : ∀ k ∈ Finset.range ((taylor (b i) p).natDegree + 1),
      ‖(taylor (b i) p).coeff k * (T - b i) ^ k‖ ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    intro k hk
    rw [norm_mul, norm_pow]
    rcases Nat.eq_zero_or_pos k with w532320 | w578897
    · rw [w532320, Polynomial.taylor_coeff_zero, hpi, norm_zero, zero_mul]
      exact hB
    · have hkle : k ≤ ((Finset.univ.erase i).card - 1) * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have h1 := Finset.mem_range.1 hk
        have h2 : s - 1 - 1 = s - 2 := by omega
        rw [h2]
        exact (Nat.le_of_lt_succ h1).trans w577688
      exact w989359 (Finset.univ.erase i) (fun l => ‖b i - b l‖) m k hm hr hd hρ hA
        (norm_nonneg _) w578897 hkle (fun w702372 w308160 => w542434 w702372 w308160 k)
  have hsum : ‖p.eval T‖ ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
      (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
        min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
    rw [heval, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_card_nsmul _ _ _ w220495
    rw [Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have w725415 : ((taylor (b i) p).natDegree + 1 : ℝ) ≤ s * m + 1 := by
    have h1 : (taylor (b i) p).natDegree ≤ s * m :=
      w577688.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h2 : ((taylor (b i) p).natDegree : ℝ) ≤ s * m := by exact_mod_cast h1
    linarith
  calc ‖p.eval T‖
      ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
          (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := hsum
    _ ≤ (s * m + 1) * (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := mul_le_mul_of_nonneg_right w725415 hB
    _ ≤ (s * m + 1) * (A * (2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m) *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w728137 hA) w196661
    _ = (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by ring

end w439130.w893729.w303889
