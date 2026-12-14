import P.M18148
set_option autoImplicit false

noncomputable section
namespace w675311
open w341306

theorem w605419 : v119115 → w605869 → w742713 → w727392 → w062374 := by
  intro _ w302158 sl co k E _ _ _ _ p m A τ δ₀ δ y hb hr hd σ J J' κ _ _ _ u u' θ ϑ ν G G' P M a B hs h
  refine ⟨B, fun φ j => ?_⟩
  obtain ⟨B₀, c, w971503, h1⟩ := w302158 k E p m A τ δ₀ δ y hb hr hd
  have s0 : 0 ≤ ∑ i, ‖φ (y i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨Φ, hΦ, e, -⟩ := h1 φ (1 + ∑ i, ‖φ (y i)‖) (le_add_of_nonneg_right s0) fun i =>
    (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hw := Metric.mem_ball_self (x := fun i => φ (τ i)) (inv_pos.2 (mul_pos (one_pos.trans_le w971503) (pow_pos (add_pos_of_pos_of_nonneg one_pos s0) c)))
  have w341183 : ∀ v, w219778 σ.d' (fun w => w910061 (Φ w : A →+* ℂ) G') (fun i => φ (τ i)) v = v680926 δ G' φ v := fun v =>
    (((co p k A J' J' _ Φ hΦ.1 hΦ.2.1).1 _ _ _ _ _ G' hs.top).2.2 p δ v _ v fun x => (sl k E p m A τ δ₀ δ y hb hr hd _ Φ hΦ).1 _ hw x v).trans (by rw [e])
  have st : ∀ (j : ℕ) v₀ (v : Fin j → Fin p → ℂ), ‖w737743 ϑ δ G' P φ (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤
      ν (w910061 (φ : A →+* ℂ) G') (P.w910061 (φ : A →+* ℂ)) * ‖θ (w910061 (φ : A →+* ℂ) G') (v680926 δ G' φ v₀)‖ * ‖w737743 ϑ δ G' P φ v‖ := fun j v₀ v => by
    have h2 := hs.iter.step p _ _ _ _ ((co p k A J J' _ Φ hΦ.1 hΦ.2.1).2 σ G G' P hs.base hs.top hs.patch) _ hw j v₀ v
    simp only [v858917, w456816, w341183, e] at h2
    exact h2
  rw [map_one, norm_one, one_pow]
  induction j with
  | zero =>
    intro I
    rw [mul_one, pow_zero, one_mul, Subsingleton.elim (fun i c => φ (M (I i) c)) ![]]
  | succ j ih =>
    intro I
    have e1 : (fun i c => φ (M (I i) c)) = (Fin.cons (fun c => φ (M (I 0) c)) fun (i : Fin j) c => φ (M (I i.succ) c) : Fin (j + 1) → _) :=
      _root_.funext fun i => Fin.cases rfl (fun _ => rfl) i
    have h3 := ih fun i => I i.succ
    have h4 := h φ (I 0)
    have h5 := mul_le_mul (le_add_of_nonneg_left (a := ν (w910061 (φ : A →+* ℂ) G') (P.w910061 (φ : A →+* ℂ)) ^ 2) zero_le_one) h4 (sq_nonneg _) (by positivity)
    rw [mul_one] at h3 ⊢
    rw [e1]
    refine (pow_le_pow_left₀ (norm_nonneg _) (st j _ _) 2).trans ?_
    rw [mul_pow, mul_pow]
    exact (mul_le_mul h5 h3 (sq_nonneg _) ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans h5)).trans_eq (by ring)
end w675311
