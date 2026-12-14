module
public import P.M93831
public import P.M48155
public import P.M45875

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

theorem w574359 (hH : w416668) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ), (∀ α, 1 ≤ q' α) →
      (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z ∧ Function.Injective Q ∧
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) ∧ ∑ j, Real.log (Q j) ≤ 2 * z ∧
      (∀ j, A j = ch.filter fun α => ((∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) : ℕ) : ℝ) * sc.T * q' α *
        (g.β * sc.T) ^ (2 * c') ≤ q α) ∧
      (∀ j, ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, w942090 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.w726261 (Q j) (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω (Q j) (A j) X)) ∧
      ∀ α ∈ ch, (w484347 Q A α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α ∧
        Real.log (q α) - Real.log (q' α) - (2 * c' + 1) * Real.log (g.β * sc.T) ≤ Real.log (w484347 Q A α) := by
  obtain ⟨c0, hc0⟩ := w618676 hH
  refine ⟨max c0 4, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' w693152 hch
  have w697155 : c0 ≤ c' := le_trans (le_max_left _ _) hc'
  have w148024 : 4 ≤ c' := le_trans (le_max_right _ _) hc'
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w693202 := hm.w297860
  have w088852 : (100 : ℝ) ≤ S := w693202.trans hm.w687568
  have w224482 : S ^ 4 ≤ sc.T := (pow_le_pow_right₀ (by linarith) w148024).trans hm.w247389
  have w376869 : (100 : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by norm_num) w088852 4).trans w224482
  have w240912 : (4 * 10 ^ 6 : ℝ) ≤ sc.T := by norm_num at w376869 ⊢; linarith
  have hr := hm.w654594
  simp only [w111917, w386538] at hr
  have w813904 : sc.T ^ c' ≤ g.β := hr.2.2.2.1
  have w195375 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans w813904
  have w216720 : 1 ≤ Real.log (sc.T / 4) := by
    have he := Real.exp_one_lt_d9
    have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ sc.T / 4)
    rwa [Real.log_exp] at this
  have w687160 : S * Real.log sc.T ≤ sc.T / 8 := by
    have hS2 : (256 : ℝ) ≤ S ^ 2 := by nlinarith
    have w194148 : (16 * S) ^ 2 ≤ sc.T := by
      calc (16 * S) ^ 2 = 256 * S ^ 2 := by ring
        _ ≤ S ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg S)
        _ = S ^ 4 := by ring
        _ ≤ sc.T := w224482
    have hsq : 16 * S ≤ Real.sqrt sc.T := (le_abs_self _).trans (Real.abs_le_sqrt w194148)
    have w988410 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 w404670
    have w154330 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos w988410
      rw [Real.log_sqrt w404670.le] at h1
      linarith
    have hss := Real.mul_self_sqrt w404670.le
    calc S * Real.log sc.T ≤ S * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left w154330 (by linarith)
      _ ≤ (Real.sqrt sc.T / 16) * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Real.sqrt sc.T * Real.sqrt sc.T / 8 := by ring
      _ = sc.T / 8 := by rw [hss]
  generalize w428303 : (g.β * sc.T) ^ (2 * c') = u at hch ⊢
  have hu : 1 ≤ u := by
    rw [← w428303]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le w195375 (by linarith))
  have hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ w139362 (sc.T / 4) sc.T →
      sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1),
        w369767 (fun ω k => X k ω) →
        N * ∑ α ∈ A, w942090 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P A X) :=
    fun A Ps hPs w749115 => hc0 c' w697155 w hw sc g S z hm σ N a q Ω hfr J A Ps hPs w749115
  obtain ⟨m, Q, w926297, w890221⟩ := w288141.w196189 ch sc.T u z S q q' _ w404670 w216720 hu w693152
    hfr.w221366 hm.w687568 w687160 (fun E hE => w968504 w240912 E hE) hG
  have w227398 : ∀ j, sc.T / 4 ≤ ((Q j : ℕ) : ℝ) ∧ ((Q j : ℕ) : ℝ) ≤ sc.T :=
    fun j => w288141.w122673 w404670.le (w926297.mem j)
  have w119461 : ∀ j, 1 ≤ Real.log ((Q j : ℕ) : ℝ) :=
    fun j => w216720.trans (Real.log_le_log (by linarith) (w227398 j).1)
  have w467818 := w288141.w140404 w404670.le hu w693152 hfr.w221366 (by linarith)
    (fun j => (w227398 j).2) w926297.ne
  have hpp : ∀ j : Fin m, (∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ)) = w288141.pp Q j :=
    w288141.w794357 Q
  refine ⟨m, Q, fun j => w288141.w597623 ch sc.T u q q' Q j, ?_, w926297.inj, w227398, ?_,
    fun j => ?_, w926297.w464261, ?_⟩
  · have := w288141.w031177 Q w119461 m le_rfl
    linarith
  · have hsum : ∑ j, Real.log ((Q j : ℕ) : ℝ) = Real.log (w288141.pp Q m) := by
      rw [w288141.w903605 Q, Nat.cast_prod, Real.log_prod]
      intro i _
      exact_mod_cast (Q i).2.pos.ne'
    rw [hsum]
    linarith
  · ext α
    simp only [w288141.w597623, Finset.mem_filter, hpp]
  · intro α hα
    have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have w944487 : (0 : ℝ) < q' α := by exact_mod_cast w693152 α
    have hu0 : 0 < u := by linarith
    have w115941 : ∃ j, ¬ ((w288141.pp Q j : ℝ) * sc.T * q' α * u ≤ q α) := ⟨m, w890221 α hα⟩
    have hk : ¬ ((w288141.pp Q (Nat.find w115941) : ℝ) * sc.T * q' α * u ≤ q α) :=
      Nat.find_spec w115941
    have w815056 : Nat.find w115941 ≤ m := Nat.find_min' w115941 (w890221 α hα)
    have hlt : ∀ j < Nat.find w115941, (w288141.pp Q j : ℝ) * sc.T * q' α * u ≤ q α :=
      fun j hj => not_not.1 (Nat.find_min w115941 hj)
    have hanti : ∀ i j, i ≤ j → (w288141.pp Q j : ℝ) * sc.T * q' α * u ≤ q α →
        (w288141.pp Q i : ℝ) * sc.T * q' α * u ≤ q α := fun i j hij w504469 =>
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast w288141.w484227 Q hij) w404670.le) w944487.le) hu0.le) w504469
    generalize Nat.find w115941 = k at hk w815056 hlt
    have w728137 : w484347 Q (fun j => w288141.w597623 ch sc.T u q q' Q j) α =
        w288141.pp Q k := by
      unfold w484347 w288141.pp
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w288141.w597623, hα]
      constructor
      · intro hj
        by_contra h
        push_neg at h
        exact hk (hanti k j h hj)
      · intro hj
        exact hlt j hj
    rw [w728137]
    have hp0 : (0 : ℝ) < w288141.pp Q k := by exact_mod_cast w288141.w700085 Q k
    constructor
    · rcases Nat.eq_zero_or_pos k with w532320 | w532320
      · subst w532320
        simpa [w288141.pp] using hch α hα
      · have hF := hlt (k - 1) (by omega)
        have hs := w288141.w193578 Q (j := k - 1) (by omega)
        rw [Nat.sub_add_cancel w532320] at hs
        rw [hs, Nat.cast_mul]
        have hp1 : (0 : ℝ) ≤ w288141.pp Q (k - 1) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (w227398 _).2 hp1) w944487.le) hu0.le) hF
    · push_neg at hk
      have w463900 := Real.log_lt_log w190203 hk
      rw [Real.log_mul (mul_pos (mul_pos hp0 w404670) w944487).ne' hu0.ne',
        Real.log_mul (mul_pos hp0 w404670).ne' w944487.ne', Real.log_mul hp0.ne' w404670.ne', ← w428303,
        Real.log_pow] at w463900
      have w874779 : Real.log sc.T ≤ Real.log (g.β * sc.T) :=
        Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le w195375)
      push_cast at w463900
      linarith

end w920300
