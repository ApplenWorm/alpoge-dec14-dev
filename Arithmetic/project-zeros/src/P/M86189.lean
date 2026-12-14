module
public import P.M03453
public import P.M26152
public import P.M22294
public import P.M56549
public import P.M35879
public import P.M99673

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w382398 : Prop :=
  ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z : ℝ} {R₀ : ℕ},
    v037641 h η β r k₀ → w648824.w841544 sc → 1 ≤ h →
    ∀ s : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    v477383.w142918 w097933 S₁ w480636 → Real.log q ≤ z → 1 ≤ z →
    w841399 h * w288658 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) + C * Real.sqrt (w021946 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ → w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10 → 0 ≤ R → 0 ≤ o →
    v542217 (w655082 h q' R₀ (v640107 (β := β) s.y)) (R₀ / (w841399 h * w288658 β r) + C * (Real.sqrt (w021946 β r + 1) * o + w480636 + 1))
      ((∑ l, (w398373 β r l : ℝ)) * D + C * w841399 h * w288658 β r * (w021946 β r + 1) * (ν + o + 1) ^ 2 +
        C * R₀ * Real.log (2 * R₀) / (w841399 h * w288658 β r) + C * (w021946 β r + 1) ^ 2 * S₁ ^ 6 * Real.log w097933)
      (C * (Real.sqrt (w021946 β r + 1) * o + w480636 + 1 / (w841399 h * w288658 β r)))

theorem w769977 : w382398 := by
  obtain ⟨w201609, hCf⟩ := w612441.w280201
  refine ⟨10 ^ 40 * (|w201609| + 1), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ w914655 k₀ D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z R₀ hnum _ w420040 s _ _
    w080981 hlq w922698 hR₀ _ hS₁ w868476 w221876 w116903
  have w934292 : (10 : ℝ) ^ 40 ≤ 10 ^ 40 * (|w201609| + 1) := by linarith [abs_nonneg w201609]
  have hK0 : (0 : ℝ) ≤ 10 ^ 40 * (|w201609| + 1) := by linarith
  have hr1 : 1 ≤ r := hnum.w879364
  have w701365 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have w146931 : (0 : ℝ) ≤ (w021946 β r : ℝ) := Nat.cast_nonneg _
  have w337119 : (2 : ℝ) ≤ (w288658 β r : ℝ) := by unfold w288658; push_cast; linarith
  have ha : 7 / 5 ≤ w841399 h := by unfold w841399; linarith
  have w038255 : 1 ≤ w841399 h * (w288658 β r : ℝ) := by
    have := mul_le_mul ha w337119 (by norm_num) (by linarith); linarith
  have hnn : 0 ≤ w841399 h * (w288658 β r : ℝ) := by linarith
  have htc : ((Real.toNNReal (w841399 h * (w288658 β r : ℝ)) : ℝ≥0) : ℝ) = w841399 h * (w288658 β r : ℝ) :=
    Real.coe_toNNReal _ hnn
  have w654578 : (1 : ℝ≥0) ≤ Real.toNNReal (w841399 h * (w288658 β r : ℝ)) := by
    rw [← NNReal.coe_le_coe, htc]; simpa using w038255
  have hδ1 := w080981.w922889
  have w264695 := w080981.w890057
  have w522544 : 0 < w480636 := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) w080981.w458423
  have w706862 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have w403464 : 0 ≤ Real.log w097933 := Real.log_nonneg (by linarith [w080981.w414919])
  have w595136 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := Nat.cast_nonneg _
  have w671926 := Real.sqrt_nonneg ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)
  have w966046 : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := mul_nonneg w671926 w706862
  have hB1 : 1 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have w547309 : 0 ≤ ∑ l, (w398373 β r l : ℝ) := Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  obtain ⟨hw1, w503105, hσ1, w413779, w753317, hRS, w646408, w114902, w644470⟩ := w037306.w784073 w934292 w337119 w146931 w595136 w922698 w221876 w547309
    (w037306.w809944 β r) w080981 hS₁ w868476
  have w193087 := w609563.w732161 (β := β) w080981 hw1 w503105 s.rat
  have hH : Real.log (∏ _α : w386538 Φ β r, (q : ℝ)) ≤
      Real.sqrt (((w021946 β r : ℝ) + 1) * ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)) ^ 2 := by
    have hc : Fintype.card (w386538 Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (w021946 β r + 1) := by
      show Fintype.card ((Φ × Fin (r + 1)) × Fin (w021946 β r + 1)) = _
      rw [Fintype.card_prod, Fintype.card_fin]
    have w990699 : 0 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := by
      have := mul_nonneg w595136 (by linarith : (0 : ℝ) ≤ z); linarith
    rw [Finset.prod_const, Finset.card_univ, hc, Real.log_pow, Real.sq_sqrt (mul_nonneg (by linarith) w990699)]
    push_cast
    have := mul_le_mul_of_nonneg_left hlq (mul_nonneg w595136 (by linarith : (0 : ℝ) ≤ (w021946 β r : ℝ) + 1))
    linarith
  have w068746 := fun i : Fin 3 =>
    w414654.w298626 w080981 (some (w592841 i)) q' hr1 hσ1 w413779 hH w753317 hRS w646408 w114902 w193087
  by_cases hX : ∃ X₀ : w131897 → w502244.Box (fun _ : w386538 Φ β r => q'), w369767 X₀
  swap
  · intro X w815779
    exact absurd ⟨X, w815779⟩ hX
  obtain ⟨X₀, w640087⟩ := hX
  have hX1 : 1 ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := by linarith
  obtain ⟨w882505, hz, hfin, hDz, hdist, w459568⟩ := v477383.w083436 (k := 3) (by norm_num) w073045 w654578
    (R₀ := R₀) w068746 (by
      rw [htc]
      linarith [w037306.w151375 (R := R) w038255 w934292 w146931 hX1 hB1 w116903 hδ1 (by linarith) w644470 hR₀]) X₀ w640087
  have hcp : w318935 w592841 ((0 : ℤ), (1 : ℤ)) := ⟨by norm_num, fun v => by fin_cases v <;> simp [w592841]⟩
  have w513829 : 0 ≤ w841399 h * (w288658 β r : ℝ) * (10 ^ 40 * (|w201609| + 1) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((w021946 β r : ℝ) + 1) +
      10 ^ 40 * (|w201609| + 1) * Real.sqrt ((w021946 β r : ℝ) + 1) * (o + 1)) :=
    mul_nonneg hnn (add_nonneg (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith)))
  have w028032 : (2 : ℝ) ≤ R₀ := by linarith
  have w395743 : 1 ≤ R₀ := by exact_mod_cast (show (1 : ℝ) ≤ R₀ by linarith)
  have hF := hCf w w073045 w882505 R₀ hz hfin (by norm_num) w395743 2 (by norm_num)
    (fun v => by fin_cases v <;> simp [w592841]) (fun v => by fin_cases v <;> simp [w592841])
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = w841399 h * (w288658 β r : ℝ) * (Real.sqrt ((w021946 β r : ℝ) + 1) * ν +
      (Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636 + 6 * w480636)) + 4 := ⟨_, rfl⟩
  have w221587 : 0 ≤ ν := le_trans (by unfold w117493; split_ifs; exacts [dist_nonneg, le_rfl]) s.w847700
  have hnz : ∀ v, dist (w882505 v) 0 ≤ M := by
    intro v
    have h1 : dist (w882505 v) (_ • (w803705 (β := β) (some (w592841 v)) q' (v640107 (β := β) s.y)).Y X₀) ≤ _ := hdist v
    rw [htc] at h1
    have hY := w903466.w373261 (Real.toNNReal (w841399 h * (w288658 β r : ℝ))) 0
      ((w803705 (β := β) (some (w592841 v)) q' (v640107 (β := β) s.y)).Y X₀)
    rw [w903466.zero_smul', NNReal.coe_zero, sub_zero, htc, abs_of_nonneg hnn] at hY
    have w911673 : w117493 (w803705 (β := β) (some (w592841 v)) q' (v640107 (β := β) s.y)) =
        dist ((w803705 (β := β) (some (w592841 v)) q' (v640107 (β := β) s.y)).Y X₀) 0 := w865476 _ X₀ w640087
    have h3 : w117493 (w803705 (β := β) (some (w592841 v)) q' (v640107 (β := β) s.y)) ≤ Real.sqrt ((w021946 β r : ℝ) + 1) * ν :=
      (w037306.w217837 hr1 _ q' _).trans ((w609563.w304113 (β := β) s.y).trans
        (mul_le_mul_of_nonneg_left s.w847700 (Real.sqrt_nonneg _)))
    have h4 := dist_triangle (w882505 v)
      ((Real.toNNReal (w841399 h * (w288658 β r : ℝ))) • (w803705 (β := β) (some (w592841 v)) q' (v640107 (β := β) s.y)).Y X₀) 0
    have h5 := mul_le_mul_of_nonneg_left h3 hnn
    rw [w911673] at h5
    rw [w357003]
    linarith
  have w646646 : 0 ≤ M := le_trans dist_nonneg (hnz 0)
  have w619914 : ∑ v, w225675 (w882505 v) ^ 2 ≤ 3 * M ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => w225675 (w882505 v) ^ 2) (M ^ 2) (fun v _ => by
      show dist (w882505 v) 0 ^ 2 ≤ M ^ 2
      rw [sq, sq]; exact mul_self_le_mul_self dist_nonneg (hnz v))
    simpa using this
  have w401236 : 0 ≤ ∑ v, w225675 (w882505 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have w886503 := Finset.sum_le_card_nsmul Finset.univ (fun v => w.d.D (w882505 v)) _ (fun v _ => hDz v)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, htc] at w886503
  have w471743 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have w229907 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 7 / 5 := by
    have e : Real.log (2 * ((2 : ℕ) : ℝ)) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e]; linarith [Real.log_two_lt_d9]
  have w606556 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; linarith)
  have w362824 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 2 * Real.log (2 * R₀) := by
    have e : (2 : ℝ) * ((3 : ℕ) : ℝ) * R₀ = 3 * (2 * R₀) := by push_cast; ring
    rw [e, Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
    have := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 * R₀ by linarith)
    linarith
  have w859586 : 0 ≤ S₁ ^ 6 * Real.log w097933 := mul_nonneg (by positivity) w403464
  have key := w037306.w549678 (t := w841399 h * (w288658 β r : ℝ)) (r' := (w021946 β r : ℝ))
    (w260169 := (∑ l, (w398373 β r l : ℝ)) * D) (w435135 := S₁ ^ 6 * Real.log w097933) (by norm_num) w038255 le_rfl hB1
    (Real.sq_sqrt (by linarith)) w221587 w116903 hδ1 w028032 w859586 w471743 w229907 w606556 w362824 w401236 w646646 w357003.le w619914
    (by linarith) hF
  have w672386 : w655082 h q' R₀ (v640107 (β := β) s.y) = v477383.w482450 w073045 (0, 1)
      (Real.toNNReal (w841399 h * (w288658 β r : ℝ))) R₀ (fun i => w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) s.y)) :=
    rfl
  rw [w672386]
  have hc := w459568 (0, 1) hcp
  simp only [Int.cast_zero, Int.cast_one, htc] at hc
  have w020163 : 0 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) * o := mul_nonneg (by linarith) w116903
  have h1t : 0 ≤ 1 / (w841399 h * (w288658 β r : ℝ)) := by positivity
  refine w975957 hc ?_ ?_ ?_
  · have := div_le_self (by norm_num : (0 : ℝ) ≤ 5) w038255
    have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ 10 ^ 40 * (|w201609| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636 + 1 by linarith)
    linarith
  · linarith
  · have e : 10 / (w841399 h * (w288658 β r : ℝ)) = 10 * (1 / (w841399 h * (w288658 β r : ℝ))) := by ring
    have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 ^ 40 * (|w201609| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636 + 1 / (w841399 h * (w288658 β r : ℝ)) by linarith)
    linarith

end w920300.v468098
