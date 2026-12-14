import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open scoped Classical

private theorem v578396 {n wt m M T D Q U B f : ℝ} (hn : 0 < n) (hwt : 0 < wt) (hm : 0 < m) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (h₁ : n ^ 2 * wt ≤ 64 * (3 * m ^ 2) * (n * (2 * M + 1) * B + D / M * (n ^ 2 * (10 * U))))
    (h₂ : T * B ≤ (2 * m ^ 2 * n + T * f) * wt) (hU : U ≤ Q * wt) (hM' : 5760 * m ^ 2 * Q * D ≤ M)
    (hT : 3456 * M * m ^ 4 ≤ T) (hf : 1728 * m ^ 2 * M * f < n) : False := by
  have M0 : 0 < M := by linarith
  have w744651 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have a : 192 * m ^ 2 * (D / M * (10 * U)) ≤ wt / 3 := by
    have : 192 * m ^ 2 * (D / M * (10 * U)) ≤ 192 * m ^ 2 * (D / M * (10 * (Q * wt))) := by gcongr
    refine this.trans ?_
    rw [show 192 * m ^ 2 * (D / M * (10 * (Q * wt))) = 5760 * m ^ 2 * Q * D / M * (wt / 3) by ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one M0).2 hM')
  have b : 576 * m ^ 2 * M * B < 2 / 3 * (n * wt) := by
    refine lt_of_mul_lt_mul_left ?_ w744651.le
    have b₁ : 576 * m ^ 2 * M * (T * B) ≤ 576 * m ^ 2 * M * ((2 * m ^ 2 * n + T * f) * wt) := by gcongr
    have b₂ : 3456 * M * m ^ 4 * (n * wt) ≤ T * (n * wt) := by gcongr
    have b₃ : 1728 * m ^ 2 * M * f * (T * wt) < n * (T * wt) := mul_lt_mul_of_pos_right hf (by positivity)
    nlinarith
  have c : 192 * m ^ 2 * ((2 * M + 1) * B) ≤ 192 * m ^ 2 * (3 * M * B) := by gcongr; linarith
  have d : n * wt ≤ 192 * m ^ 2 * ((2 * M + 1) * B) + n * (192 * m ^ 2 * (D / M * (10 * U))) :=
    le_of_mul_le_mul_left (by nlinarith) hn
  nlinarith [mul_le_mul_of_nonneg_left a hn.le]

theorem w734877 : w047994 → w844380 → w978397 → v532899 → w831177 → w608183 → w248003 → v683949 → w308220 → w156350 → v014580 := by
  intro p1 w523972 w564439 s1 w624511 w033666 w574061 w727708 w924752 w618897 K L _ _ _ _ S w385834 O₁ O₂ ρ₁ ρ₂ hD
  obtain ⟨τ₁, A, hA⟩ := s1 K L S
  have hC := w624511 K L S τ₁ A hA
  obtain ⟨-, ⟨c₁, -, hN⟩, ⟨c₂, -, -⟩, -, -, -, w795580, -⟩ := id hD
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := w564439 L S.P.m O₁ O₂ c₁ c₂
  obtain ⟨F₁, hF₁, w144644⟩ := w033666 K L S w385834 O₁ O₂ ρ₁ ρ₂ τ₁ τ₁ hD hC
  choose! w056596 w144644 using w144644
  have dist := w523972 K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hl : ∀ w ∈ S.Λ.S, 0 < S.Λ.v153197 w := (dist 0 0 0).1
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have w169137 : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => (hl w hw).le
  have hwt : 0 < S.Λ.wt := w169137.lt_of_ne fun h => by have := S.hwt; rw [← h] at this; linarith
  have hm := S.P.w078760
  have hM' : 1 ≤ S.P.M' := le_trans (by have := S.P.hQ; have := S.P.hD; exact Nat.succ_le_of_lt (by positivity)) S.P.hM'
  have w613879 : S.P.N < S.X.card := hN.trans_le (card_le_card (filter_subset _ _))
  have w945698 : 4096 * (S.P.m ^ 2 * S.P.M' * S.P.fail) ≤ S.P.N := by
    refine le_trans (le_of_eq ?_) S.P.hN
    unfold w478944.fail w478944.w370372; ring
  have hf1 : 1 ≤ S.P.fail := Nat.succ_le_of_lt (by unfold w478944.fail w478944.w370372; positivity)
  have hb₁ : S.P.fail ≤ S.P.m ^ 2 * S.P.M' * S.P.fail := Nat.le_mul_of_pos_left _ (by positivity)
  have hb₂ : S.P.m ^ 2 ≤ S.P.m ^ 2 * S.P.M' * S.P.fail := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have w304552 : 1 ≤ S.P.m ^ 2 := Nat.succ_le_of_lt (by positivity)
  have w772659 : ∀ x ∈ S.X, x ∉ F₁ → S.s x ∈ w056596 x := fun x hx hF => ((w144644 x hx hF).1 _).2 .refl
  have closed : ∀ x ∈ S.X, x ∉ F₁ → ∀ v ∈ w056596 x, ∀ v', v155653 O₁ O₂ v v' → v' ∈ w056596 x := fun x hx hF v w573381 v' h =>
    ((w144644 x hx hF).1 _).2 ((((w144644 x hx hF).1 _).1 w573381).tail h)
  have quot : ∀ v, v359527 O₁ O₂ v → P.eval v / Q.eval v = w353116 O₁ O₂ v := fun v w573381 => by
    rw [(hPQ v w573381).2, mul_div_cancel_left₀ _ (hPQ v w573381).1]
  have hP0 : P ≠ 0 := by
    obtain ⟨x, hx, hF⟩ := exists_mem_notMem_of_card_lt_card (show F₁.card < S.X.card by omega)
    obtain ⟨v, w573381, w713276⟩ := w727708 L O₁ O₂ (w056596 x) ⟨_, w772659 x hx hF⟩ fun v w573381 =>
      ⟨((w144644 x hx hF).2.2 v w573381).1, ((w144644 x hx hF).2.2 v w573381).2.1, closed x hx hF v w573381⟩
    rintro rfl
    exact w713276 (by rw [← quot v ((w144644 x hx hF).2.2 v w573381).1]; simp)
  set Y := (S.X \ F₁).filter fun x => P.eval (S.s x) ≠ 0 with hY
  have w735110 : ∀ x ∈ Y, x ∈ S.X ∧ x ∉ F₁ ∧ P.eval (S.s x) ≠ 0 := fun x hx =>
    ⟨(mem_sdiff.1 (mem_filter.1 hx).1).1, (mem_sdiff.1 (mem_filter.1 hx).1).2, (mem_filter.1 hx).2⟩
  have w776505 : S.X.card ≤ Y.card + S.P.fail + 3 * S.P.m ^ 2 := by
    have a := card_filter_add_card_filter_not (s := S.X \ F₁) fun x => P.eval (S.s x) ≠ 0
    have b : ((S.X \ F₁).filter fun x => ¬ P.eval (S.s x) ≠ 0).card ≤ P.natDegree := by
      rw [← card_image_of_injective _ S.s.injective]
      refine card_le_degree_of_subset_roots fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_def.2 hz)
      exact (mem_roots hP0).2 (not_not.1 (mem_filter.1 hx).2)
    have c := le_card_sdiff F₁ S.X
    rw [← hY] at a
    omega
  have w278090 : ∀ w ∈ S.Λ.S, ∀ x ∈ Y, ∃ v ∈ w056596 x, w (w353116 O₁ O₂ (S.s x)) ≤ w (w353116 O₁ O₂ v - w353116 O₁ O₂ (S.s x)) := by
    intro w hw x hx
    obtain ⟨hx, hF, w713276⟩ := w735110 x hx
    have full := ((w144644 x hx hF).2.2 _ (w772659 x hx hF)).1
    have h0 : w353116 O₁ O₂ (S.s x) ≠ 0 := fun h => w713276 (by rw [(hPQ _ full).2, h, mul_zero])
    by_contra hn
    push Not at hn
    have hs := sum_induction (s := w056596 x) (fun v => w353116 O₁ O₂ v - w353116 O₁ O₂ (S.s x)) (fun t => w t < w (w353116 O₁ O₂ (S.s x)))
      (fun a b ha hb => (w.add_le a b).trans_lt (max_lt ha hb)) (by simpa using FinitePlace.pos_iff.2 h0) hn
    rw [sum_sub_distrib, w574061 L S.P.m O₁ O₂ (w056596 x) c₁ c₂ w795580 fun v w573381 =>
      ⟨((w144644 x hx hF).2.2 v w573381).1, closed x hx hF v w573381⟩, zero_sub, map_neg_eq_map, sum_const, nsmul_eq_mul, map_mul,
      (p1 L w _ (S.Λ.prime w hw) (S.Λ.small w hw)).1 _ (card_pos.2 ⟨_, w772659 x hx hF⟩) ?_, one_mul] at hs
    · exact lt_irrefl _ hs
    · have a := (w144644 x hx hF).2.1
      have b := S.Λ.w641148 w hw
      have c := S.P.hp
      have d : S.P.m ≤ 4 * S.P.m * S.P.s₁ ^ 2 := by
        have : 0 < S.P.s₁ := by have := S.P.hs₁; omega
        calc S.P.m = 1 * S.P.m * 1 := by ring
          _ ≤ _ := by gcongr; · norm_num
                      · exact Nat.succ_le_of_lt (by positivity)
      omega
  choose! f hf using w278090
  have w416683 : finrank ℚ K ≤ S.P.D := (Nat.le_self_pow two_ne_zero _).trans S.hD
  have loc : ∀ w, ∃ a e : K, e ≠ 0 ∧ (w ∈ S.Λ.S → (Y.card : ℝ) ^ 2 * S.Λ.v153197 w ≤ 64 * (3 * S.P.m ^ 2 : ℕ) *
      (Y.card * (2 * S.P.M' + 1) * (Y.filter fun x =>
        ¬ v157470 w ![(S.s x - S.s a) / S.s e, 1] ![(f w x - S.s a) / S.s e, 1] < 1).card * S.Λ.v153197 w +
        S.P.D / S.P.M' * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (S.s x - S.s x'))|)) := by
    intro w
    by_cases hw : w ∈ S.Λ.S
    · obtain ⟨a, e, he, h⟩ := w618897 K L S.s w (S.Λ.p w) S.P.D S.P.M' (3 * S.P.m ^ 2) Y P Q (f w) (S.Λ.prime w hw)
        (S.Λ.small w hw) hM' w416683 (by omega) (by omega) hP hQ (by
          intro x hx
          obtain ⟨hx', hF, w713276⟩ := w735110 x hx
          have full := ((w144644 x hx' hF).2.2 _ (w772659 x hx' hF)).1
          refine ⟨w713276, (hPQ _ full).1, ?_⟩
          rw [quot _ full, quot _ ((w144644 x hx' hF).2.2 _ (hf w hw x hx).1).1]
          exact (hf w hw x hx).2)
      exact ⟨a, e, he, fun _ => h⟩
    · exact ⟨0, 1, one_ne_zero, fun h => absurd h hw⟩
  choose a e he hloc using loc
  let τ₂ : w370243 K L := ⟨a, e, he⟩
  obtain ⟨F₂, hF₂, w093700⟩ := w033666 K L S w385834 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD hC
  let sep : FinitePlace L → L → L → Prop := fun w x v => ¬ v157470 w ![τ₂.u S.s x w, 1] ![τ₂.u S.s v w, 1] < 1
  let g : K → ℝ := fun x => ∑ w ∈ S.Λ.S, if sep w (S.s x) (f w x) then S.Λ.v153197 w else 0
  have w536135 : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  have w586492 : ∀ x, 0 ≤ g x := fun x => sum_nonneg fun w hw => by split_ifs; exacts [(hl w hw).le, le_rfl]
  have g1 : ∀ x, g x ≤ S.Λ.wt := fun x => sum_le_sum fun w hw => by split_ifs; exacts [le_rfl, (hl w hw).le]
  have g2 : ∀ x ∈ Y, x ∉ F₂ → S.P.T * g x ≤ 2 * S.P.m ^ 2 * S.Λ.wt := by
    intro x hx hF
    obtain ⟨hx', hF', -⟩ := w735110 x hx
    obtain ⟨C₂, h₂⟩ := w093700 x hx' hF
    have a : g x ≤ ∑ v ∈ C₂, S.w283051 τ₂ (S.s x) v :=
      calc g x ≤ ∑ w ∈ S.Λ.S, ∑ v ∈ C₂, if sep w (S.s x) v then S.Λ.v153197 w else 0 :=
            sum_le_sum fun w hw => single_le_sum (f := fun v => if sep w (S.s x) v then S.Λ.v153197 w else 0)
              (fun v _ => by split_ifs; exacts [(hl w hw).le, le_rfl])
              ((h₂.1 _).2 (((w144644 x hx' hF').1 _).1 (hf w hw x hx).1))
        _ = ∑ v ∈ C₂, ∑ w ∈ S.Λ.S, if sep w (S.s x) v then S.Λ.v153197 w else 0 := sum_comm
        _ ≤ _ := sum_le_sum fun v _ => by
            rw [← sum_filter]
            exact (dist (τ₂.u S.s (S.s x)) (τ₂.u S.s v) 0).2.2.2.2
    have b : (C₂.card : ℝ) ≤ S.P.m := by exact_mod_cast h₂.2.1
    calc S.P.T * g x ≤ ∑ v ∈ C₂, S.P.T * S.w283051 τ₂ (S.s x) v := by rw [← mul_sum]; gcongr
      _ ≤ ∑ _v ∈ C₂, 2 * S.P.m * S.Λ.wt := sum_le_sum fun v w573381 => (h₂.2.2 v w573381).2.2
      _ = C₂.card * (2 * S.P.m * S.Λ.wt) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ S.P.m * (2 * S.P.m * S.Λ.wt) := by gcongr
      _ = _ := by ring
  have hB : S.P.T * ∑ x ∈ Y, g x ≤ (2 * S.P.m ^ 2 * Y.card + S.P.T * S.P.fail) * S.Λ.wt := by
    have b : ((Y.filter fun x => x ∈ F₂).card : ℝ) ≤ S.P.fail := by
      exact_mod_cast (card_le_card fun x hx => (mem_filter.1 hx).2).trans hF₂
    calc S.P.T * ∑ x ∈ Y, g x = ∑ x ∈ Y, S.P.T * g x := mul_sum _ _ _
      _ ≤ ∑ x ∈ Y, (2 * S.P.m ^ 2 * S.Λ.wt + if x ∈ F₂ then S.P.T * S.Λ.wt else 0) := sum_le_sum fun x hx => by
          split_ifs with h
          · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left (g1 x) w536135)
          · rw [add_zero]; exact g2 x hx h
      _ = Y.card * (2 * S.P.m ^ 2 * S.Λ.wt) + (Y.filter fun x => x ∈ F₂).card * (S.P.T * S.Λ.wt) := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ Y.card * (2 * S.P.m ^ 2 * S.Λ.wt) + S.P.fail * (S.P.T * S.Λ.wt) := by gcongr
      _ = _ := by ring
  have ht : ∀ x ∈ S.X, logHeight₁ (S.s x) ≤ 2 * S.U := by
    intro x hx
    have a := (S.w117456 x hx).2.2
    have b := (abs_le.1 (S.A.close (S.s x))).1
    have c : (1 : ℝ) ≤ S.P.E * S.P.s₀ := by
      have hs₀ : 0 < S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
      have hM : 0 < S.P.M := by have := S.P.hM; omega
      have hs₁ : 0 < S.P.s₁ := by have := S.P.hs₁; omega
      have hE : 0 < S.P.E := lt_of_lt_of_le (by positivity) S.P.hE
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hE hs₀)
    nlinarith [S.A.nonneg (S.s x)]
  have w463900 : ∑ w ∈ S.Λ.S, ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (S.s x - S.s x'))| ≤ (Y.card : ℝ) ^ 2 * (10 * S.U) := by
    rw [sum_comm]
    calc _ ≤ ∑ _x ∈ Y, ∑ w978001 ∈ Y, 10 * S.U := sum_le_sum fun x hx => by
          rw [sum_comm]
          refine sum_le_sum fun x' hx' => (w924752 L _ _).trans ?_
          have a := logHeight₁_sub_le (S.s x) (S.s x')
          rw [totalWeight_eq_finrank] at a
          have b : (finrank ℚ L : ℝ) * Real.log 2 ≤ S.U * 1 :=
            mul_le_mul S.hU (by have := Real.log_two_lt_d9; linarith) (Real.log_nonneg one_le_two) (by linarith)
          linarith [ht x (w735110 x hx).1, ht x' (w735110 x' hx').1]
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have hsum : ∑ w ∈ S.Λ.S, ((Y.filter fun x => sep w (S.s x) (f w x)).card : ℝ) * S.Λ.v153197 w = ∑ x ∈ Y, g x := by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine v578396 (n := Y.card) (wt := S.Λ.wt) (m := S.P.m) (M := S.P.M') (T := S.P.T) (D := S.P.D) (Q := S.P.Q)
    (U := S.U) (B := ∑ x ∈ Y, g x) (f := S.P.fail) (by exact_mod_cast (by omega : 0 < Y.card)) hwt
    (by exact_mod_cast (by omega : 0 < S.P.m)) (by exact_mod_cast hM') (Nat.cast_nonneg _)
    (sum_nonneg fun x _ => w586492 x) ?_ hB S.hwt (by exact_mod_cast S.P.hM') (by exact_mod_cast S.P.hT) ?_
  · calc (Y.card : ℝ) ^ 2 * S.Λ.wt = ∑ w ∈ S.Λ.S, (Y.card : ℝ) ^ 2 * S.Λ.v153197 w := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun w hw => hloc w hw
      _ = 64 * (3 * S.P.m ^ 2) * (Y.card * (2 * S.P.M' + 1) * ∑ x ∈ Y, g x + S.P.D / S.P.M' *
          ∑ w ∈ S.Λ.S, ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (S.s x - S.s x'))|) := by
          rw [← hsum, mul_sum S.Λ.S, mul_sum S.Λ.S, ← sum_add_distrib, mul_sum S.Λ.S]
          refine sum_congr rfl fun w _ => ?_
          have e' : (Y.filter fun x => sep w (S.s x) (f w x)) = Y.filter fun x =>
              ¬ v157470 w ![(S.s x - S.s (a w)) / S.s (e w), 1] ![(f w x - S.s (a w)) / S.s (e w), 1] < 1 := by
            ext x; simp only [mem_filter]; rfl
          rw [e']
          push_cast
          ring
      _ ≤ _ := by gcongr
  · have : 1728 * S.P.m ^ 2 * S.P.M' * S.P.fail < Y.card := by
      have : 1728 * S.P.m ^ 2 * S.P.M' * S.P.fail = 1728 * (S.P.m ^ 2 * S.P.M' * S.P.fail) := by ring
      omega
    exact_mod_cast this

end w018216.v568754
