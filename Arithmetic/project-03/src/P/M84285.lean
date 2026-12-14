module
public import P.M05058
public import P.M98778

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w115591 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (w859874 Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [w859874, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold w859874
    exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem w912622 (a b : ℕ) (x y : ℤ) : 0 ≤ w136728 a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem w214810 {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β) (w819175 : 1 ≤ C0)
    (w821773 : 0 ≤ C1) (h : v475981 a b δ β' C0 C1 Φ) : v475981 a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := w115591 Φ
  have w463900 : 1 ≤ Real.log (w136728 a b x y) := le_trans (by nlinarith [mul_nonneg w821773 hL]) hX
  have hpos : 0 < w136728 a b x y := by
    rcases (w912622 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at w463900; linarith
  have hX1 : 1 ≤ w136728 a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem w630445 (h : w015975) : w528308 := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (w859874 Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem w504761 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, v285448 (Fin 3) Unit Unit 2 1 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  obtain ⟨J₀, Q, hH⟩ := w019570 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem w748107 (hP : w544701) (hL : w829290)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, v285448 (Fin 3) Unit Unit 2 1 k J₀ Q) : w015975 := by
  intro a b δ β hβ w459030
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => w214810 hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.w641148⟩ hd⟩

theorem w636718 {B : ℕ → ℕ} (hB : w109773 B) (hP : w544701) (hL : w829290) {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - w417255 a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : v999155 a b δ Φ) :
    v475981 a b δ (1 / ((n : ℝ) + 1)) (w084692 B a b δ n) (w656644 B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.w641148 hn
  have w809222 : 3 ≤ w375935 δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (w375935 δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.w641148 hG hN hC Φ hΦ
  simpa [w084692, w656644] using this

theorem w871317 {B : ℕ → ℕ} (hB : w109773 B) (hP : w544701) (hL : w829290) : w881086 (w084692 B) (w656644 B) :=
  fun _ _ _ _ hn Φ hΦ => w636718 hB hP hL hn Φ hΦ

theorem w999864 : Computable fun q : ℕ × ℕ × ℕ × ℕ => w375935 q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact v100079 (w947723 (w947723 hδ (w040872 (w947723 (w040872 (w004186 3) hδ) (w004186 4)) (w947723 hn (w004186 1)))) (w004186 2)) (w004186 8)

theorem w582945 : Computable fun q : ℕ × ℕ => w375935 q.1 q.2 :=
  v100079 (w947723 (w947723 Computable.fst (w040872 (w947723 (w040872 (w004186 3) Computable.fst) (w004186 4))
    (w947723 Computable.snd (w004186 1)))) (w004186 2)) (w004186 8)

theorem w692047 {B : ℕ → ℕ} (w010438 : Computable B) (h : w881086 (w084692 B) (w656644 B)) : w123765 := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => w084692 B q.1 q.2.1 q.2.2.1 q.2.2.2 := w947723 (w010438.comp w999864) (w004186 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => w656644 B q.1 q.2.1 q.2.2.1 q.2.2.2 := w947723 (w010438.comp w999864) (w004186 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem w491095 {B : ℕ → ℕ} (w010438 : Computable B) (h : w593926 (w360850 (w084692 B)) (w226747 (w656644 B))) : w090082 := by
  have c0 : Computable fun q : ℕ × ℕ => w360850 (w084692 B) q.1 q.2 :=
    w947723 (w947723 (w947723 (w010438.comp w582945) (w004186 1)) (w040872 (w040872 (w004186 4) Computable.fst) (w947723 Computable.snd (w004186 1))))
      (w004186 4)
  have c1 : Computable fun q : ℕ × ℕ => w226747 (w656644 B) q.1 q.2 :=
    w947723 (w947723 (w010438.comp w582945) (w004186 1)) (w040872 (w040872 (w004186 4) (w947723 Computable.fst (w004186 1)))
      (w947723 Computable.snd (w004186 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem w399230 (β : ℝ) : 6 - 2 * w316110 β = 6 - Real.sqrt 30 - β := by
  unfold w316110
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  linarith

theorem w547076 {β w214124 : ℝ} (hX : w379987 β w214124) : w974600 β w214124 := by
  intro c x y hD hF w966046
  have hs := w764709 c x y
  have w713276 : 4 * w478572 c x y ^ 3 ≠ w792351 c x y ^ 2 := by
    intro he
    have h0 : 27 * w431151 c * w931733 c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (w478572 c x y) (w792351 c x y)).2 w713276 w966046
  have e2 : ((4 * w478572 c x y ^ 3 - w792351 c x y ^ 2 : ℤ) : ℝ) = 27 * (w431151 c : ℝ) * (w931733 c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [w399230]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (w931733 c x y : ℝ)), abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem w294103 (h : w901072) : w575222 :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => w547076 hX

theorem w904549 {w214124 : ℕ → ℕ} (hH : w407923 w214124) (w784561 : w591012) : w006829 w214124 ∧ w105740 w214124 := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := w547076 (hH n hn)
    exact ⟨hf, (w784561 _ _ (by positivity) hn hf).1⟩
  · exact (w784561 _ _ (by positivity) hn (w547076 (hH n hn))).2

theorem w467394 (h : w575222) (w784561 : w591012) : w527328 ∧ w186674 :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun w214124 hX => (w784561 β w214124 hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun w214124 hX => (w784561 β w214124 hβ hβ' hX).2⟩

end w439130.v447140
