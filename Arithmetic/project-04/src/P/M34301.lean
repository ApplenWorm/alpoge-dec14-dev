import P.M61470
import P.M63908

set_option autoImplicit false
namespace w258468.w436639.C
open w258468.C w803620

theorem w872102 (w907786 : w258468.C.w329354) (w102136 : w258468.C.w108477) (one : w258468.C.w018890) (w676138 : w803620.w846000) : w258468.C.w922810 := by
  rintro n b w097175 w277002 ih k K _ _ _ _ fg σ _ _ z D w357546 _ μ l' w331580 w281695 rfl w310890 w379032 lw'
  classical
  obtain ⟨l, lw, least⟩ : ∃ l, Lw D μ l ∧ ∀ m, Lw D μ m → l ≤ m := ⟨_, Nat.find_spec (⟨l', lw'⟩ : ∃ l, Lw D μ l), fun m => Nat.find_min' _⟩
  obtain ⟨β, s0, s1⟩ : ∃ β : ℕ → ℕ, β 0 = 1 ∧ ∀ d, β (d + 1) = b d := ⟨fun d => d.casesOn 1 b, rfl, fun _ => rfl⟩
  have w221899 : Monotone β := monotone_nat_of_le_succ fun d => by
    cases d with
    | zero => rw [s0, s1]; exact w277002
    | succ d => rw [s1, s1]; exact w097175 d.le_succ
  have w564077 : ∀ d, 0 < β d := fun d => (s0.ge.trans (w221899 d.zero_le) : 1 ≤ β d)
  rw [show ∏ d ∈ Finset.range (Fintype.card σ), b d = ∏ d ∈ Finset.range (Fintype.card σ + 1), β d by simp only [Finset.prod_range_succ', s0, s1, mul_one]]
  refine ⟨l, (le_or_gt l (2 * (32 * (Fintype.card σ + 3) ^ 3 * β (Fintype.card σ)))).elim (w445136 w564077) fun w641148 => ?_, lw⟩
  obtain ⟨w524152, tb, w285131⟩ := v439092 fg w357546.tb (w281695 trivial)
  obtain ⟨E, w864189, -⟩ := (w676138 k (RatFunc K) w524152 (Option σ) _ tb).1
  obtain ⟨v1, J, w847787, g1, lo⟩ := w907786 k K (RatFunc K) σ z D RatFunc.X E w357546 RatFunc.adjoin_X w864189 μ l w379032 lw
  have w857491 : ∀ c j, v844034 D μ (RatFunc.X : RatFunc K) c ^ (j + 1) ≤ v844034 D μ RatFunc.X ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j h => rw [pow_succ, add_one_mul (j + 1)]; exact (mul_le_mul' h le_rfl).trans (v1 _ _).2
  have w416359 : ∀ d, (0 : ℝ) < (4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) := fun d => Nat.cast_pos.2 (by have := w564077 d; positivity)
  refine v655071 w564077 w847787 lo (w102136 k (RatFunc K) w524152 w285131 (Fintype.card σ + 1) (tb.cardinalMk_eq_trdeg.symm.trans (by simp)) (v844034 D μ RatFunc.X (2 * l * J))
    (fun d => ((4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) : ℝ)⁻¹) (v1 _ 0).1 (fun e => ?_) g1 (fun d => inv_pos.2 (w416359 d))
    (fun d d' q => inv_anti₀ (w416359 d) (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (w221899 q)))))) fun F d j N w983202 tr lt w271445 w279451 => ?_)
  · have := lo 1 one_pos
    rw [pow_one, e, finrank_bot, mul_zero, one_mul] at this
    exact (mul_pos lw.1 (pow_pos w847787 _)).not_ge this
  rw [inv_mul_le_iff₀' (w416359 d), ← Nat.cast_mul, Nat.cast_le]
  rcases N.eq_zero_or_pos with rfl | w314287
  · exact Nat.zero_le _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w271445.ne'
  obtain ⟨ι, w674330, w399631, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3, w560602⟩, w531508⟩ := w279451
  obtain ⟨m, le, q⟩ := one k K (RatFunc K) σ z D RatFunc.X E w357546 RatFunc.adjoin_X w864189 μ l F w331580 (w281695 trivial) w310890 w379032 lw d (β d) ((j + 1) * (2 * l * J) / N + 1) ((j + 1) * (2 * l * J)) N w983202 tr
    (Nat.le_of_lt_succ lt) (w564077 d) (by rintro d' rfl; rw [s1]; exact ih d' (Nat.lt_of_succ_lt_succ lt)) (mul_pos w271445 (mul_pos (mul_pos two_pos lw.1) w847787))
    ((Nat.lt_mul_div_succ _ w314287).le.trans_eq (mul_comm _ _)) ⟨ι, w674330, w399631, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3.trans (w857491 _ j), w560602⟩, w531508⟩
  exact v455516 ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (w221899 (Nat.le_of_lt_succ lt)))).trans_lt w641148) ((least m q).trans le)

end w258468.w436639.C
