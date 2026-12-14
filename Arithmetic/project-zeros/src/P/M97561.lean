module

public import P.M00699
public import P.M67811
public import P.M94480
public import P.M18009
public import P.M95884
public import P.M68962
public import P.M27829
public import P.M59365

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w388193 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → w189047} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ ζ ζ' : ∀ α, w551197 w sc (q α) (w858600 h η P α),
      w623087 (w889322.v361912 fun α => (ζ α).tow889322) (w889322.v361912 fun α => (ζ' α).tow889322) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨w269188, C₀, hS⟩ := w954998 hH
  refine ⟨w269188, C₀, 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hS ce hce
  refine ⟨max c₁ 6000, ?_⟩
  intro B x w743383 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq ζ ζ'
  have hΘ : 100 ≤ Θ := s.step.ge
  have w671688 : Θ ^ 6000 ≤ sc.T :=
    (pow_le_pow_right₀ (by linarith) (le_max_right c₁ 6000)).trans s.step.pow_le
  have hsup := (hc₁ (w := w) (U := sc.T / 4) hx (w456370.mono hx (le_max_left _ _) le_rfl le_rfl s) hm le_rfl).1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hT : (0 : ℝ) < sc.T := by linarith
  have w038678 : ∀ α, w623087 (ζ α).tow889322 (ζ' α).tow889322 (2 / sc.T) := by
    intro α
    have hb : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
      have := s.step.w370372
      linarith
    obtain ⟨Q, w307765, hQq, w328297, w869645, w127002⟩ :=
      w967668.w114238 hΘ w671688 hb (q α) (NeZero.pos (q α)) (hq α)
    haveI : NeZero Q := ⟨w307765.ne'⟩
    obtain ⟨J⟩ := (hsup (P α) (hP α)).1 Q w328297 w127002
    exact w648824.w831460 hQq w869645 J (ζ α) (ζ' α)
  have h2 : 2 / sc.T ≤ η := by
    have hη := s.step.w910063
    have w155282 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans w671688
    have h1 : 1 ≤ η * Θ := by
      have h := mul_le_mul_of_nonneg_left s.step.eta hη.le
      rwa [mul_inv_cancel₀ hη.ne'] at h
    rw [div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left w155282 hη.le, mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Θ)]
  intro X hX
  refine (w623087.v361912 w038678 X hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

theorem w686041 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → w189047} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ (J : ∀ α, w.w514595 sc (q α) (w858600 h η P α)) (ζ : ∀ α, w551197 w sc (q α) (w858600 h η P α)),
      w623087 (w889322.v361912 fun α => (J α).tow223076.tow889322) (w889322.v361912 fun α => (ζ α).tow889322) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨w269188, C₀, C, hC, H⟩ := w388193 hH
  obtain ⟨w833587, H₁⟩ := w707852 0
  refine ⟨max w269188 w833587, C₀, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc⟩ := H ce (le_of_max_le_left hce)
  obtain ⟨c₂, hc₂⟩ := H₁ ce (le_of_max_le_right hce)
  refine ⟨max (max c c₂) 6000, ?_⟩
  intro B x w743383 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq J ζ
  have hT := (hc₂ hx (w456370.mono hx (le_trans (le_max_right c c₂) (le_max_left _ _)) (Nat.zero_le _) le_rfl s)).1
  have hΘ : 100 ≤ Θ := s.step.ge
  have w671688 : Θ ^ 6000 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (le_max_right _ _)).trans s.step.pow_le
  have w080981 := (w967668.w117725 hΘ w671688).1
  have hcell : ∀ α, ∃ w183258 : w551197 w sc (q α) (w858600 h η P α), w183258.tow889322 = (J α).tow223076.tow889322 := by
    intro α
    obtain ⟨w183258, h₀, _⟩ := w648824.w985539 hT ((hq α).trans w080981) (J α)
    exact ⟨w183258, h₀⟩
  choose w183258 w856923 using hcell
  have key := hc hx (w456370.mono hx (le_trans (le_max_left c c₂) (le_max_left _ _)) le_rfl le_rfl s) hm hP hq w183258 ζ
  simpa only [w856923] using key

theorem w880529 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → w189047} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
    ∀ s : v568754 w sc h η P q D R o ε, w117493 s.y ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x w743383 Θ w sc h η σ _ _ _ P m q _ D R o ε hx s hm hP hq ho w939206 hε st
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.w370779.w712866)
  have hη := s.step.w910063
  have w387727 : η ≤ 1 / 50 := s.step.w536597.trans (by norm_num)
  have hR : 0 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by positivity
  by_cases hU : ∃ X : w131897 → Box q, w369767 X
  · obtain ⟨X, hX⟩ := hU
    rw [w865476 _ X hX]
    have hBc := (w834876 (E := fun α ω => X ω α)).1 hX
    have w359042 : ∀ α, (st.ζ α).Y (fun o => X o α) ∈ w816920 w.A (fun o => X o α) :=
      fun α => ⟨(st.ζ α).fix _ (hBc.1 α), (st.ζ α).mean _ (hBc.1 α)⟩
    have P' : w225675 ((w889322.v361912 fun α => (st.ζ α).tow889322).Y X) ^ 2 = ∑ α, w225675 ((st.ζ α).Y fun o => X o α) ^ 2 := by
      rw [← w206583]
      simp only [← w206583]
      exact w648824.w662499.w448256 hBc.2 w359042 w359042
    have w857782 : 1 / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hT
    have w038678 : ∀ α, w225675 ((st.ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
      intro α
      have e1 := (abs_le.1 ((st.good α).w803044 _ (hBc.1 α))).2
      have e2 := v599355.w243482.w837374 (n := sc.n) hh hη w387727 hm (hP α)
      linarith
    have hpi : w225675 ((w889322.v361912 fun α => (st.ζ α).tow889322).Y X) ^ 2 ≤ ((m : ℝ) + 1) * Fintype.card σ := by
      rw [P']
      calc ∑ α, w225675 ((st.ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
            Finset.sum_le_sum fun α _ => w038678 α
        _ = ((m : ℝ) + 1) * Fintype.card σ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hsq : w225675 ((w889322.v361912 fun α => (st.ζ α).tow889322).Y X) ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card σ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hpi)
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt sc.n + 1 := by
      have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) sc.n)
      have w143865 := Real.sqrt_nonneg (sc.n : ℝ)
      have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
      calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((Real.sqrt sc.n + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt sc.n + 1 := Real.sqrt_sq (by positivity)
    have hd := st.w305471 X hX
    have w631905 : w225675 (st.y.Y X) ≤ dist (st.y.Y X) ((w889322.v361912 fun α => (st.ζ α).tow889322).Y X) +
        w225675 ((w889322.v361912 fun α => (st.ζ α).tow889322).Y X) := dist_triangle _ _ _
    have hs0 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hs0]
  · unfold w117493
    rw [dif_neg hU]
    exact hR

theorem w647929 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → w189047} {m : ℕ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) →
    ∀ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α) ≤ m := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x w743383 Θ w sc h η σ _ _ _ P m hx s hm hP α
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.w370779.w712866)
  exact v599355.w243482.w837374 hh s.step.w910063 (s.step.w536597.trans (by norm_num)) hm (hP α)

end w920300.v468098.w167928
