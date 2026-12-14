module

public import P.M80571
public import P.M80458

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w665938
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032
open w883580.Field.v690086.w993584.w323032.w426546 w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : w541013 L)

theorem w037822 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h2 : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast (E.p.1.P).2.two_le
  have h₁ : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h₂ : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) h2 _
  linarith [E.pow_le]

theorem w625194 : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := E.sc.ω.w) (by rw [E.sc.ω.w654244]; norm_num)
  exact (Nat.cast_nonneg _).trans (E.sc.w694196 P hP).2

theorem w397440 {m Q : ℕ} (hQ : E.v886155 m 0 Q) : Q ≤ E.top := by
  rcases hQ.2.2 with h | h
  · have w053036 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact (Nat.le_mul_of_pos_right Q w053036).trans h
  · exact h.le

theorem w097543 {m Q : ℕ} [NeZero Q] (hQ : E.v886155 m 0 Q) :
    (Fintype.card E.w.D : ℝ) * Real.log Q ≤ 2 * E.Z ^ 6 := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hP : (1 : ℝ) ≤ E.P := by exact_mod_cast (E.p.1.P).2.one_lt.le
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w717004 : (Q : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have := w397440 E hQ
    unfold w541013.top at this
    exact_mod_cast this
  have w119461 : Real.log Q ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log w307765 w717004
  have w985095 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have w672429 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w464893 : 0 ≤ Real.log E.P := Real.log_nonneg hP
  have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc0 : (0 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := Nat.cast_nonneg _
  calc (Fintype.card E.w.D : ℝ) * Real.log Q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
        mul_le_mul_of_nonneg_left w119461 w579870
    _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card E.w.D * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hc (w985095.trans w672429) (by positivity) (by positivity)
    _ ≤ 2 * E.Z ^ 6 := by
        have h5 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
        nlinarith [show E.Z ^ 6 = E.Z ^ 5 * E.Z by ring]

theorem w688224 {ι : Type} [Fintype ι] [DecidableEq ι] {κ m Q : ℕ} {q : ι → ℕ} [∀ z, NeZero (q z)]
    {x y : ι} (hQ : E.v886155 m 0 Q) (hq : ∀ z, z ≠ x → q z = Q) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hZT : E.Z ^ (κ + 7) ≤ E.sc.T) :
    (Fintype.card (w378841 E.w q x y) : ℝ) ≤ Real.exp E.sc.T := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have hfac : ∀ γ : w130799 x y, (Fintype.card (w778835 E.w.D (q γ.1)) : ℝ) ≤ Real.exp (2 * E.Z ^ 6) := by
    intro γ
    have hQ' : NeZero Q := ⟨by rw [← hq γ.1 γ.2.1]; exact NeZero.ne _⟩
    have he : q γ.1 = Q := hq γ.1 γ.2.1
    refine w515253 ?_
    rw [he]
    exact w097543 E hQ
  have w220781 : (Fintype.card (w130799 x y) : ℝ) ≤ E.Z ^ κ :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  rw [Fintype.card_pi]
  push_cast
  calc (∏ γ : w130799 x y, (Fintype.card (w778835 E.w.D (q γ.1)) : ℝ)) ≤ ∏ w472892 : w130799 x y, Real.exp (2 * E.Z ^ 6) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => hfac γ)
    _ = Real.exp (Fintype.card (w130799 x y) * (2 * E.Z ^ 6)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp E.sc.T := by
        refine Real.exp_le_exp.mpr ?_
        calc (Fintype.card (w130799 x y) : ℝ) * (2 * E.Z ^ 6) ≤ E.Z ^ κ * (E.Z * E.Z ^ 6) :=
              mul_le_mul w220781 (by nlinarith [pow_pos (by linarith : (0:ℝ) < E.Z) 6]) (by positivity) (by positivity)
          _ = E.Z ^ (κ + 7) := by ring
          _ ≤ E.sc.T := hZT

theorem w953305 (j : ℕ) : E.g.β ≤ E.w368455 j := by
  have w814361 : 0 < E.g.β := E.g.w751549
  unfold w541013.w368455
  exact le_mul_of_one_le_right w814361.le (Real.one_le_exp (mul_nonneg (by positivity) E.g.w890138.le))

theorem w391808 : 0 < E.w348346 ∧ E.w348346 ≤ 1 / 50 := by
  have hη := E.g.w890138
  have hN1 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  have w502008 := E.w530073
  unfold w541013.w348346
  constructor
  · exact mul_pos (by linarith) hη
  · have : ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith

theorem w518708 {j₁ : ℕ} (hj : j₁ < E.w646443) (hZT : E.Z ≤ E.sc.T) :
    E.w368455 j₁ * Real.exp E.w348346 ≤ E.g.β * E.sc.T ^ 2 := by
  have hη := E.g.w890138
  have w814361 : 0 < E.g.β := E.g.w751549
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.w487912]
  have hK : (E.g.K : ℝ) = E.N₁ * E.w646443 := by exact_mod_cast E.w749008
  have w706711 : (j₁ : ℝ) + 1 ≤ E.w646443 := by exact_mod_cast hj
  have w595136 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have w745081 : (j₁ : ℝ) * E.N₁ + (E.N₁ - 1) ≤ E.N₁ * E.w646443 := by nlinarith
  have w354342 : (j₁ : ℝ) * E.N₁ * E.g.η + E.w348346 ≤ E.g.K * E.g.η := by
    unfold w541013.w348346
    rw [hK]
    have := mul_le_mul_of_nonneg_right w745081 hη.le
    linarith
  have w040200 : Real.exp (E.g.K * E.g.η) ≤ E.sc.T := E.w419725.trans hZT
  calc E.w368455 j₁ * Real.exp E.w348346 = E.g.β * Real.exp ((j₁ : ℝ) * E.N₁ * E.g.η + E.w348346) := by
        rw [w541013.w368455, Real.exp_add]; ring
    _ ≤ E.g.β * Real.exp (E.g.K * E.g.η) := by gcongr
    _ ≤ E.g.β * E.sc.T := by gcongr
    _ ≤ E.g.β * E.sc.T ^ 2 := by
        gcongr
        calc E.sc.T = E.sc.T * 1 := (mul_one _).symm
          _ ≤ E.sc.T * E.sc.T := by gcongr
          _ = E.sc.T ^ 2 := (sq _).symm

theorem w511471 {k : ℝ} (hk : 2 ≤ k) : Real.exp E.w348346 ≤ k * (1 - 1 / E.sc.T) := by
  obtain ⟨w308160, w239942⟩ := w391808 E
  have hT := E.sc.w487912
  have he := Real.add_one_le_exp (-E.w348346)
  have hep := Real.exp_pos E.w348346
  have hmul : Real.exp E.w348346 * Real.exp (-E.w348346) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp E.w348346 ≤ 50 / 49 := by nlinarith
  have hTi : 1 / E.sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  have h3 : 2 * (1 - 1 / E.sc.T) ≤ k * (1 - 1 / E.sc.T) := mul_le_mul_of_nonneg_right hk (by linarith)
  linarith

end w920300.w665938

end
