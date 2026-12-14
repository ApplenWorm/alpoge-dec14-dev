import P.M54950

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466

namespace w809233

theorem w887932 (k : ℕ) : ∑ v : Fin (k + 2), (v467792 v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [v467792, Fin.val_succ]
  ring

end w809233

theorem w761960 : w809233 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj w731726 w027689
  have ok := hs.ok
  obtain ⟨C', rfl, w046396⟩ := w439130.w181769.w508889 (C₀ := 10) hA le_rfl 1 (w439130.w181769.v836415 (by intro _ _; omega))
  have w046396 := w439130.w181769.w412563.1 w046396 s ok
  have hw := w439130.w181769.w412563.1 w439130.w181769.w889128 s ok
  have w376869 := w439130.w181769.w412563.1 (w439130.w181769.w861565 8 1 (w439130.w181769.w056155 (by norm_num))
    (w439130.w181769.v836415 (by intro _ _; omega))) s ok
  obtain ⟨ht, w326185, w308795⟩ := w439130.w181769.w412563.1 w439130.w181769.w580555 s ok
  rw [pow_one] at w376869
  have hlo : 0 ≤ lo (w439130.w181769.v066965 s) s.lam := by linarith [hw.w406919]
  have e : (w170394 (w439130.w181769.v066965 s) s.lam : ℝ) = lo (w439130.w181769.v066965 s) s.lam := Real.coe_toNNReal _ hlo
  have w513829 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, w418967⟩ := w046396 U.y₁ U.y₂ _ _ _ _ U.w211068 U.w402857 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := w170394 (w439130.w181769.v066965 s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (w439130.w181769.v594492 s + 1 + (w439130.w181769.v594492 s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (w124642 (w439130.w181769.v594492 s) + 2), ∃ u, A.w152852 u ∧ w322661 u 1 R ∧
      d.D u ≤ v467792 v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (v467792 v • c • w) ≤ 2 ∧ |u.v463997| ≤ 2 := by
    intro v
    have w573381 : (v467792 v : ℝ) ≤ 1 := by unfold v467792; split_ifs <;> norm_num
    obtain ⟨u, fin, w484530, hD, w305471, mean⟩ := (hz.smul hA (v467792 v)).v189190 hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (w439130.w181769.v594492 s + 1 + (w439130.w181769.v594492 s + 1) + 1) := by positivity
        nlinarith [(v467792 v).2])
    exact ⟨u, fin, w484530, hD, by simpa using w305471, by simpa using mean⟩
  choose u fin w484530 hD w305471 mean using round
  have w850081 : ∀ v, (v467792 v • U.g v • c • w).v463997 = 0 := fun v => by
    rw [w560912.w064075, (w099116 _ _).2, hz.mean, mul_zero]
  have w752278 : ∀ v, dist (U.g v • u v) (v467792 v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (v467792 v), _root_.dist_smul]
    exact w305471 v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, w225675 (c • w), ?_, fun v => ⟨(fin v).v481252 _,
    w438137.1 ((w840213 (U.g v)).2 (w484530 v)), by rw [(w099116 _ _).2]; exact mean v, by rw [w225675, w225675, ← _root_.dist_smul (U.g v) (c • w) 0, w834850], w752278 v,
    (w473092 (w280452 A) _ (w850081 v)).1.trans (w752278 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.w316874 _ (fin v)
      _ ≤ ∑ v, (v467792 v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, w809233.w887932, e, v333875]
        push_cast
        ring
  · have hti : lo (w439130.w181769.v066965 s) s.lam * s.w109547 1 ≤ 1 := by
      rw [Sc.w109547, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.w135209.v873474 U.lift₂).v873474 w418967).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [w484024]
    refine v645675.w012465 (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.w015129 U.w442218 (fun E E' hE w745764 => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [v645675.w501155, w379801.w460046, w379801.w046540, v746865.w817772, w903466.v039638, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (w933315 _ _ ((𝒮 p).v133105 ((𝒮 p).T.w950745 j 1 E))
      ((𝒮 p).v133105 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' w745764]

end w439130.E.w969710
