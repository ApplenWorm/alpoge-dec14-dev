import P.M69477

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem w967029 : w942697 := by
  intro k hF hA hN hG hR hI hV L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ σ₀ hs w645331 hd
  have hC := k.w482450
  have h := k.w453110 ht
  obtain ⟨Z, w617143, w020316⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l, l1, -, w079641⟩ := hR L Ω F t ht ι s hs0 Z w617143
  have hσ := (w020316 l l1).1
  have h1 := fun b => (hA L Ω F t ht ι s hs0 b).1 l
  generalize w493449 Ω s l = σ at hσ w079641 h1
  rw [(hI L Ω F t ht ι s hs0 ι s Φ Φ σ₀ σ hs hs hs hs w645331).2 hσ]
  have p := (((hF L Ω F t ht ι s hs0).2.2.2.1 σ hσ.1).2).1 hσ.2.1
  have hz : ∀ y ∈ (w095070 Ω s σ).support, w095070 Ω s σ y = 1 := fun y hy => by
    have h2 := Finsupp.mem_support_iff.1 hy
    have h3 := w079641 y
    have h4 : (0 : ℤ) ≤ _ := p y
    omega
  have e1 : ∑ y ∈ (w095070 Ω s σ).support, Finsupp.single y 1 = w095070 Ω s σ :=
    (Finset.sum_congr rfl fun y hy => by rw [hz y hy]).trans (Finsupp.sum_single _)
  have h0 : ∀ b : w267866 L t, w162444 s 1 b.1 σ ≠ 0 := fun b => by
    obtain ⟨c, c1, c2, -⟩ := (((hA L Ω F t ht ι s hs0 b).2 1).2 σ (by simpa using hσ.2.1)).1 hσ.1
    exact c2 ▸ (map_ne_zero _).2 c1
  have hm := w107876 k hN ht hs0 hσ.1 hσ.2.1
  have w573381 := (w053154.v665726 h).le h hm fun b => w094607 ▸ w599189 (pos_iff_ne_zero.2 (h0 b)) (h1 b)
  have step : ∀ n : ℕ, w180682 (fun b : w267866 L t => w162444 s (n + 1) b.1) (w169090 Ω ((n + 1) • w574403 Ω s)) ≤
      w180682 (fun b : w267866 L t => w162444 s n b.1) (w169090 Ω (n • w574403 Ω s)) + (n + 1) * v952775 L t s s σ := fun n => by
    have a1 := hV L Ω F t ht ι s hs0 (n + 1) (w095070 Ω s σ).support
    rw [e1] at a1
    have hi : ∀ φ, σ * φ ∈ w169090 Ω ((n + 1) • w574403 Ω s - w095070 Ω s σ) ↔ φ ∈ w169090 Ω (n • w574403 Ω s) := fun φ => by
      rcases eq_or_ne φ 0 with rfl | hφ
      · simp
      rw [hC.w335429, hC.w335429]
      refine forall_congr' fun x => ?_
      rw [x.w428718 hφ, x.w428718 (mul_ne_zero hσ.1 hφ), hC.w633397 Ω F x _ _ hσ.1 hφ, succ_nsmul, w095070,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, v432712 hC.w907986 hσ.1]
      omega
    have hW : (w169090 Ω ((n + 1) • w574403 Ω s - w095070 Ω s σ)).map (LinearMap.mulLeft Ω σ⁻¹) = w169090 Ω (n • w574403 Ω s) := by
      ext φ
      refine ⟨?_, fun hφ => ⟨_, (hi φ).2 hφ, by simp [hσ.1]⟩⟩
      rintro ⟨v, w573381, rfl⟩
      exact (hi _).1 (by simpa [hσ.1] using w573381)
    have hD := k.w246212.degree L Ω t ht F F F
    have w057948 := hD.sub _ _ _ (hN L Ω F t ht ι s hs0 (n + 1)) (w916034 hC.w335429 (sub_le_self _ p))
    have a2 := hD.map_le _ (fun b : w267866 L t => w162444 s n b.1) (LinearMap.mulLeft Ω σ⁻¹) _
      (fun b => (w162444 s 1 b.1 σ)⁻¹) w057948 (hW ▸ hN L Ω F t ht ι s hs0 n)
      (fun b => pos_iff_ne_zero.2 (inv_ne_zero (h0 b))) (by simpa only [w012748] using (hm.v480196 h).1) fun b v w573381 => by
        have := (((hA L Ω F t ht ι s hs0 b).2 n).2 _ (hW ▸ Submodule.mem_map_of_mem w573381)).2.2 Φ σ hs hσ
        rw [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hσ.1] at this
        rw [this, inv_mul_cancel_left₀ (h0 b), LinearMap.mulLeft_apply]
    rw [hW, LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero hσ.1)), inf_bot_eq,
      (k.w268020 L Ω t ht F _ _ 0 w057948).1] at a2
    simp only [w012748, (hm.v480196 h).2] at a2
    have a3 := hC.w470990 Ω F (n • w574403 Ω s) (by rw [← natCast_zsmul, v211053.w276862]; positivity)
    rw [← natCast_zsmul (w574403 Ω s) n, v211053.w276862, natCast_zsmul] at a3
    have w560602 : (finrank Ω (w169090 Ω (n • w574403 Ω s)) : ℝ) ≤ (n + 1) * (w574403 Ω s).v957260 := by
      have : (finrank Ω (w169090 Ω (n • w574403 Ω s)) : ℤ) ≤ (n + 1) * (w574403 Ω s).v957260 := by linarith
      exact_mod_cast this
    have w531508 := mul_le_mul_of_nonneg_right w560602 w573381
    rw [v952775, Finsupp.sum, Finset.sum_congr rfl (g := fun y => v818239 L s t y) fun y hy => by simp [hz y hy]]
    push_cast at a1
    linarith
  generalize v952775 L t s s σ = r at step
  have key : ∀ n : ℕ, w180682 (fun b : w267866 L t => w162444 s n b.1) (w169090 Ω (n • w574403 Ω s)) ≤
      w180682 (fun b : w267866 L t => w162444 s 0 b.1) (w169090 Ω ((0 : ℕ) • w574403 Ω s)) + n * (n + 1) / 2 * r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  generalize w180682 (fun b : w267866 L t => w162444 s 0 b.1) (w169090 Ω ((0 : ℕ) • w574403 Ω s)) = a at key
  refine ⟨|a| + |r|, fun n => (key n).trans ?_⟩
  have := Nat.cast_nonneg (α := ℝ) n
  nlinarith [le_abs_self a, le_abs_self r, abs_nonneg a, abs_nonneg r]

end w439130.w893729.Inter
