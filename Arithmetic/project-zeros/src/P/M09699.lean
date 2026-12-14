module

public import P.M51188
public import P.M48366

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w594603

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

set_option maxHeartbeats 800000 in
theorem w090156 {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)]
    (ha : e.w077896 a q) (w158765 : a ≤ 2) {Hn lo U : ℝ} (w691000 : 1 ≤ Hn) (hT : 2 ≤ sc.T)
    (hq : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U)
    (Q' : σ → ℕ) [∀ α, NeZero (Q' α)] (hQ' : ∀ α, (e.w342685 a q α : ℝ) * sc.T ^ 10 ≤ Q' α)
    (w221743 : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - Real.log Hn - 20 * Real.log sc.T) :
    ∃ (Q₀ : σ → ℕ) (_ : ∀ α, NeZero (Q₀ α)) (_ : ∀ α, NeZero (e.w342685 a Q₀ α)),
      e.w077896 a Q₀ ∧ (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U) ∧
      (∀ α, (Q' α : ℝ) * sc.T ^ 4 ≤ e.w342685 a Q₀ α) ∧
      (∀ α, lo ≤ Real.log (e.w342685 a Q₀ α) ∧ Real.log (e.w342685 a Q₀ α) ≤ U) ∧
      ∀ π, Hn * sc.T ^ 4 * Q₀ (e.lo π) ≤ Q₀ (e.up π) := by
  classical
  have w404670 : (0:ℝ) < sc.T := by linarith
  have ha0 : 0 < a := ha.1
  have w236818 : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have w932067 : (a:ℝ) ≤ 2 := by exact_mod_cast w158765
  have w081190 : (0:ℝ) < Hn := by linarith
  have hs : (0:ℝ) < sc.T ^ 10 := by positivity
  set u : ℝ := sc.T ^ 4 with hu
  have w965860 : (16:ℝ) ≤ u := by
    have h : (2:ℝ) ^ 4 ≤ sc.T ^ 4 := by gcongr
    rw [hu]; norm_num at h; linarith
  have w146387 : ∀ β, (1:ℝ) ≤ Q' β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q' β))
  have w094685 : ∀ β, (1:ℝ) ≤ q β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q β))
  have hbound : ∀ β, (Q' β : ℝ) * Hn * u ^ 5 ≤ Real.exp U := by
    intro β
    have h := (w221743 β).2
    have hQp : (0:ℝ) < Q' β := by linarith [w146387 β]
    have hpos : (0:ℝ) < (Q' β : ℝ) * Hn * u ^ 5 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, hu, Real.log_pow]
    push_cast
    linarith
  have key : ∀ X : ℝ, 0 ≤ X → X * Hn * u ^ 5 ≤ Real.exp U →
      8 * (X * u) ≤ Real.exp U ∧ 40 * (Hn * u ^ 2 * X) ≤ Real.exp U := by
    intro X hX h
    have h4 : (16:ℝ) ^ 4 ≤ u ^ 4 := by gcongr
    have h3 : (16:ℝ) ^ 3 ≤ u ^ 3 := by gcongr
    have w265392 : 8 ≤ Hn * u ^ 4 := by nlinarith
    have hu3 : 40 ≤ u ^ 3 := by nlinarith
    have w815779 : 0 ≤ X * u := mul_nonneg hX (by linarith)
    have w311048 : 0 ≤ Hn * u ^ 2 * X := mul_nonneg (by positivity) hX
    constructor
    · calc 8 * (X * u) = (X * u) * 8 := by ring
        _ ≤ (X * u) * (Hn * u ^ 4) := mul_le_mul_of_nonneg_left w265392 w815779
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
    · calc 40 * (Hn * u ^ 2 * X) = (Hn * u ^ 2 * X) * 40 := by ring
        _ ≤ (Hn * u ^ 2 * X) * u ^ 3 := mul_le_mul_of_nonneg_left hu3 w311048
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
  have w627072 : ∀ (x : ℕ) (β : σ), (Q' β : ℝ) ≤ x → (x : ℝ) ≤ Real.exp U →
      lo ≤ Real.log x ∧ Real.log x ≤ U := by
    intro x β h1 h2
    have hx : (0:ℝ) < x := lt_of_lt_of_le (by linarith [w146387 β]) h1
    refine ⟨le_trans (w221743 β).1 (Real.log_le_log (by linarith [w146387 β]) h1), ?_⟩
    have := Real.log_le_log hx h2
    rwa [Real.log_exp] at this
  have w770412 : ∀ (r : σ → ℕ) (π : Pl), e.w342685 a r (e.up π) = a * r (e.up π) := by
    intro r π; simp [w561867.w342685, w561867.up]
  have w130279 : ∀ (r : σ → ℕ) (π : Pl), e.w342685 a r (e.lo π) = r (e.lo π) / a := by
    intro r π; simp [w561867.w342685, w561867.lo]
  have w778440 : ∀ (r : σ → ℕ) (j : w776805), e.w342685 a r (e (Sum.inr j)) = r (e (Sum.inr j)) := by
    intro r j; simp [w561867.w342685]
  obtain ⟨c, hc⟩ : ∃ c : σ → ℕ, ∀ β, c β = ⌈(Q' β : ℝ) * u⌉₊ := ⟨_, fun _ => rfl⟩
  have w005232 : ∀ β, (Q' β : ℝ) * u ≤ c β := fun β => by rw [hc]; exact Nat.le_ceil _
  have hcu : ∀ β, (c β : ℝ) ≤ 2 * ((Q' β : ℝ) * u) := fun β => by
    have h1 : (1:ℝ) ≤ Q' β * u := by nlinarith [w146387 β]
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Q' β * u by linarith)
    rw [hc]; linarith
  obtain ⟨d, hd⟩ : ∃ d : Pl → ℕ, ∀ π, d π = ⌈Hn * u * ((a * c (e.lo π) : ℕ) : ℝ)⌉₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q₀, w686030⟩ : ∃ Q₀ : σ → ℕ, ∀ α, Q₀ α = Sum.elim
      (fun p : Pl × Fin 2 => if p.2 = 0 then c α + d p.1 else a * c α) (fun _ => c α) (e.symm α) :=
    ⟨_, fun _ => rfl⟩
  have w884515 : ∀ π, Q₀ (e.up π) = c (e.up π) + d π := by
    intro π; rw [w686030]; simp [w561867.up]
  have w328297 : ∀ π, Q₀ (e.lo π) = a * c (e.lo π) := by
    intro π; rw [w686030]; simp [w561867.lo]
  have w778897 : ∀ j, Q₀ (e (Sum.inr j)) = c (e (Sum.inr j)) := by
    intro j; rw [w686030]; simp
  have w264725 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ (Q' α : ℝ) ≤ Q₀ α ∧ (Q₀ α : ℝ) ≤ Real.exp U ∧
      (Q' α : ℝ) * u ≤ e.w342685 a Q₀ α ∧ (e.w342685 a Q₀ α : ℝ) ≤ Real.exp U := by
    have w974735 : ∀ π, (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.up π) ∧ (Q' (e.up π) : ℝ) ≤ Q₀ (e.up π) ∧
        (Q₀ (e.up π) : ℝ) ≤ Real.exp U ∧ (Q' (e.up π) : ℝ) * u ≤ e.w342685 a Q₀ (e.up π) ∧
        (e.w342685 a Q₀ (e.up π) : ℝ) ≤ Real.exp U := by
      intro π
      have h := hQ' (e.up π)
      rw [w770412] at h
      push_cast at h
      rw [w770412, w884515]
      push_cast
      have w659561 := w146387 (e.up π)
      have hQl := w146387 (e.lo π)
      have w375063 := w005232 (e.up π)
      have w057772 := hcu (e.up π)
      have w816740 := hcu (e.lo π)
      have w579870 : (0:ℝ) ≤ d π := Nat.cast_nonneg _
      have w679150 : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q' (e.up π) := by
        have : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ a * q (e.up π) * sc.T ^ 10 := by
          have : (0:ℝ) ≤ q (e.up π) * sc.T ^ 10 := by positivity
          nlinarith
        linarith
      have w773891 : (Q' (e.up π) : ℝ) ≤ Q' (e.up π) * u := by nlinarith
      have hac : (a : ℝ) * c (e.lo π) ≤ 4 * ((Q' (e.lo π) : ℝ) * u) := by
        have : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
        nlinarith
      have w484462 : (d π : ℝ) ≤ 5 * (Hn * u ^ 2 * Q' (e.lo π)) := by
        have h2 := Nat.ceil_lt_add_one
          (show (0:ℝ) ≤ Hn * u * ((a * c (e.lo π) : ℕ) : ℝ) by positivity)
        rw [← hd] at h2
        push_cast at h2
        have h3 : Hn * u * ((a : ℝ) * c (e.lo π)) ≤ Hn * u * (4 * ((Q' (e.lo π) : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hac (by positivity)
        have h4 : (1:ℝ) ≤ Hn * u ^ 2 * Q' (e.lo π) := by
          have : (1:ℝ) ≤ u ^ 2 := by nlinarith
          have : (1:ℝ) ≤ Hn * u ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have w456038 := (key _ (by linarith) (hbound (e.up π))).1
      have w475049 := (key _ (by linarith) (hbound (e.lo π))).2
      have hsum : (c (e.up π) : ℝ) + d π ≤ Real.exp U / 2 := by nlinarith
      have w022392 : (0:ℝ) ≤ (c (e.up π) : ℝ) + d π := by positivity
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    have hlo : ∀ π, (q (e.lo π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.lo π) ∧ (Q' (e.lo π) : ℝ) ≤ Q₀ (e.lo π) ∧
        (Q₀ (e.lo π) : ℝ) ≤ Real.exp U ∧ (Q' (e.lo π) : ℝ) * u ≤ e.w342685 a Q₀ (e.lo π) ∧
        (e.w342685 a Q₀ (e.lo π) : ℝ) ≤ Real.exp U := by
      intro π
      obtain ⟨m, hm⟩ := ha.2 π
      have h := hQ' (e.lo π)
      rw [w130279, hm, Nat.mul_div_cancel_left m ha0] at h
      rw [w130279, w328297, Nat.mul_div_cancel_left _ ha0, hm]
      push_cast
      have hQl := w146387 (e.lo π)
      have w375063 := w005232 (e.lo π)
      have w057772 := hcu (e.lo π)
      have hc0 : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
      have w773891 : (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      have w456038 := (key _ (by linarith) (hbound (e.lo π))).1
      have hm0 : (0:ℝ) ≤ m * sc.T ^ 10 := by positivity
      have hac : (c (e.lo π) : ℝ) ≤ a * c (e.lo π) := by nlinarith
      refine ⟨?_, by linarith, by nlinarith, w375063, by linarith⟩
      have : (a : ℝ) * m * sc.T ^ 10 ≤ 2 * (m * sc.T ^ 10) := by nlinarith
      have : 2 * (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      nlinarith
    have w759487 : ∀ j, (q (e (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ (e (Sum.inr j)) ∧
        (Q' (e (Sum.inr j)) : ℝ) ≤ Q₀ (e (Sum.inr j)) ∧ (Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U ∧
        (Q' (e (Sum.inr j)) : ℝ) * u ≤ e.w342685 a Q₀ (e (Sum.inr j)) ∧
        (e.w342685 a Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U := by
      intro j
      have h := hQ' (e (Sum.inr j))
      rw [w778440] at h
      rw [w778440, w778897]
      have hQl := w146387 (e (Sum.inr j))
      have w375063 := w005232 (e (Sum.inr j))
      have w057772 := hcu (e (Sum.inr j))
      have w773891 : (Q' (e (Sum.inr j)) : ℝ) ≤ Q' (e (Sum.inr j)) * u := by nlinarith
      have w456038 := (key _ (by linarith) (hbound (e (Sum.inr j)))).1
      refine ⟨by linarith, by linarith, by linarith, w375063, by linarith⟩
    intro α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact w974735 π
      · exact hlo π
    · exact w759487 j
  refine ⟨Q₀, fun α => ⟨?_⟩, fun α => ⟨?_⟩, ⟨ha.1, fun π => ?_⟩, fun α => (w264725 α).1,
    fun α => w627072 _ α (w264725 α).2.1 (w264725 α).2.2.1, fun α => (w264725 α).2.2.2.1,
    fun α => w627072 _ α (by nlinarith [(w264725 α).2.2.2.1, w146387 α]) (w264725 α).2.2.2.2, fun π => ?_⟩
  · have h1 : (0:ℝ) < Q₀ α := lt_of_lt_of_le (mul_pos (by linarith [w094685 α]) hs) (w264725 α).1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · have h1 : (0:ℝ) < e.w342685 a Q₀ α :=
      lt_of_lt_of_le (mul_pos (by linarith [w146387 α]) (by linarith)) (w264725 α).2.2.2.1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · rw [w328297]; exact dvd_mul_right a _
  · rw [w328297, w884515, hd]
    have h1 := Nat.le_ceil (Hn * u * ((a * c (e.lo π) : ℕ) : ℝ))
    have h0 : (0:ℝ) ≤ c (e.up π) := Nat.cast_nonneg _
    push_cast at h1 ⊢
    linarith

end w920300.w502244.w594603
