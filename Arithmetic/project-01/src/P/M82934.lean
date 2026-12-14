import P.M59175
import P.M00409

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w178017
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

theorem w997364 : w400157 := by
  intro A d n W j z hz hz'
  have hB := W.w886819
  have e : W.t = Real.log W.J := rfl
  rw [e] at hz
  have w739633 : (20 : ℝ) ≤ Real.log W.J := by
    have := hB.w115822.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : Real.log W.J ^ 2 = Real.log W.J * Real.log W.J := sq _
  have w039145 := mul_le_mul_of_nonneg_right hB.w115822.1 (by linarith : (0 : ℝ) ≤ Real.log W.J)
  have hC : (W.C : ℝ) * Real.log W.J ≤ z := by linarith
  have w632629 : (0 : ℝ) ≤ W.J := by linarith [hB.w144903]
  have w333658 : 0 ≤ z := by nlinarith
  exact W.w647818.w119324 W.hA j hC hz' (w080701.w355114 w632629 w333658 0)

theorem w408988 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have w306891 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right w306891 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem w379715 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < v066965 J ∧ v066965 J < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ w080701.v579514 (v066965 J) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ w927159 J Λ ∧ w927159 J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨w458178, w387727⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ w080701.lo (v066965 J) l ∧ w080701.lo (v066965 J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold w080701.v579514 at h1
    unfold w080701.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have w721472 : 0 ≤ w080701.v489123 (v066965 J) ∧ w080701.v489123 (v066965 J) ≤ 1 := by
    unfold w080701.v489123
    have hpos : 0 < 1 - v066965 J / 4 := by linarith
    have hr1 : 1 ≤ (1 + v066965 J / 2) / (1 - v066965 J / 4) := by
      rw [one_le_div hpos]; linarith
    have w367731 : (1 + v066965 J / 2) / (1 - v066965 J / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + v066965 J / 2) / (1 - v066965 J / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) w721472.1, ?_⟩
  calc w927159 J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) w721472.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem w945282 {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (w513829 : 20 ≤ J) (w333658 : 0 ≤ z)
    (hz : z ≤ 2 * J) (w336326 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (w357838 : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have w004267 : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact w004267
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ w336326 (by positivity)
  have w694113 := mul_le_mul e2 hz w333658 (by positivity)
  have w033666 : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left w357838 (by positivity)
  have w574061 : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have w727708 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add w033666 w574061) (by positivity)
  have w674330 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have w399631 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have w456038 := mul_le_mul_of_nonneg_right (w408988 ht hpb (2 * b + 3) (by omega)) w632629
  have w475049 := mul_le_mul_of_nonneg_right (w408988 ht hpb (b + 2) (by omega)) w632629
  have w303567 := w408988 ht hpb (2 * b + 14) (by omega)
  have w303204 : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem w320127 {c J : ℝ} (w513829 : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem w943679 {J z : ℝ} {n p : ℕ} (w513829 : 20 ≤ J) (ht : 11 * (n : ℝ) + 20 ≤ Real.log J)
    (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have w632629 : 0 < J := by linarith
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w939195 : Real.exp (Real.log J) = J := Real.exp_log w632629
  have w773064 : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have w652714 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) w652714 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, w939195]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ Real.log J * Real.log J :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem w773803 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have w846707 : 0 < t := by linarith
  have w957859 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have w824431 := w408988 ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have w513829 : 1 ≤ J := by linarith
  have w303204 : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have w896916 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [w957859]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem w511461 : w448445 := by
  intro w676101 A d n W j z hz hz'
  obtain ⟨y, w757149, err, ⟨fin, w501155⟩, sl⟩ := w676101 W j z hz hz'
  have hB := W.w886819
  have e : W.t = Real.log W.J := rfl
  simp only [w178017.w676101, w178017.w513643, w178017.w302694, w178017.w690414, e] at hz hz' ⊢
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w579674 : (20 : ℝ) ≤ Real.log W.J := by linarith [hB.w115822.2.1]
  have w632629 : 0 < W.J := by linarith [hB.w144903]
  have w333658 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ w927159 W.J W.Λ ∧ w927159 W.J W.Λ ≤ 2 * Real.log W.J ^ 2 * Real.log W.J ^ (2 * W.b) :=
    w379715 (by linarith) (w684300 W.w647818.w865349) W.w647818.mem W.w647818.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.J := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.w115822.2.1]
  have hH := w945282 w579674 hB.w233750 hB.w144903 w333658 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.w115822.2.2
    hB.w524004 hB.w006057
  have hD := d.w285291 fin
  have hsum : ∑ P ∈ w716541 W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (w716541 W.J)]
  have hM2 := w320127 w632629 (w410900 (w716541 W.J) err sl.w354834 (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((w716541 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149).card : ℝ) ≤ w757149.card := by
    have hsub : ((w716541 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        w757149 := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (w716541 W.J).filter fun P => P.1 ∈ w757149 ∨ W.J⁻¹ ^ 2 < err P, fin, w501155, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have w087246 : Real.log W.J ^ W.b * Real.log W.J ^ W.C = Real.log W.J ^ (W.b + W.C) := by ring
    have w105579 : (Real.log W.J ^ (W.b + 5)) ^ 2 = Real.log W.J ^ (2 * W.b + 10) := by ring
    rw [w087246, w105579] at h0
    exact h0
  · have hsub : ((w716541 W.J).filter fun P => P.1 ∈ w757149 ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((w716541 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149) ∪ ((w716541 W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((w716541 W.J).filter fun P => P.1 ∈ w757149 ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((w716541 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149).card : ℝ) +
          (((w716541 W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.w057403]
  · intro P hP w982678
    have hnot : ¬ (P.1 ∈ w757149 ∨ W.J⁻¹ ^ 2 < err P) := fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    obtain ⟨-, h1, h2⟩ := w387030 w632629.le hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, w904687, w655835⟩ := w651118 z ((P : ℕ) ^ n)
    have w441161 := (w655835 w333658).trans (w943679 hB.w144903 hB.w115822.2.1 hz h2)
    refine ⟨E, by unfold w395727; exact ⟨w904687, w441161⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E w904687 w441161).trans
      (w773803 w579674 hB.w233750 hB.w006057 (sl.w354834 P) hnot.2)

end w439130.E.w178017
