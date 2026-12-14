module
public import P.M71440
public import P.M04769
public import P.M68962

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

variable {w : w883580.w178017}

namespace w788208

theorem w726423 {η : ℝ} {m : ℕ} {f : ℤ → ℕ} (hη : 0 < η) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (w189047.w225257 f).v364617 m 0 (w771498.w355499 η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a b hab
    show w189047.w225257 f b k ≤ w189047.w225257 f a k
    unfold w189047.w225257
    split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num
  · intro j k
    unfold w189047.w225257
    split_ifs <;> simp
  · intro j k hj
    have := hm k
    unfold w189047.w225257
    rw [if_neg (by omega)]
  · intro j k w713276
    have hf : f k ≠ 0 := by
      intro h0
      apply w713276
      simp [w189047.w225257, h0]
    obtain ⟨h1, h2⟩ := hs k hf
    have hk : (0 : ℝ) < k := by
      by_contra hc
      push_neg at hc
      have w371724 : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.2 w371724
      linarith
    constructor
    · exact_mod_cast hk.le
    · unfold w771498.w355499
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [← Real.log_exp (((k : ℝ) + 1) * η)]
        exact Real.log_le_log (Real.exp_pos _) h2
      have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      nlinarith

theorem w445997 {P : w189047} {m : ℕ} {k₁ : ℤ} (hP : P.v364617 m 0 k₁) (η : ℝ) :
    P.w321324 0 η = fun _ _ => 0 := by
  funext j μ
  unfold w189047.w321324
  split_ifs
  · simp only [div_zero, Real.log_zero, zero_div, Int.ceil_zero, zero_sub]
    by_contra w713276
    have := (hP.2.2.2 j (-1) w713276).1
    omega
  · rfl

theorem w872890 (P : w189047) (h η : ℝ) : P.w321324 h η = P.w321324 (-h) η := by
  funext j μ
  unfold w189047.w321324
  split_ifs
  · rw [div_neg, Real.log_neg_eq_log]
  · rfl

theorem w210081 {P : w189047} {m n : ℕ} {h η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 50)
    (hP : P.v364617 m 0 (w771498.w355499 η)) : w081091 n (P.w321324 h η) (P.w321324 h η) ≤ m := by
  have pos : ∀ h' : ℝ, 0 < h' → w081091 n (P.w321324 h' η) (P.w321324 h' η) ≤ m := by
    intro h' hh'
    have hmono : w081091 n (P.w321324 h' η) (P.w321324 h' η) ≤
        w081091 (max n m) (P.w321324 h' η) (P.w321324 h' η) := by
      unfold w081091
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n m)) fun j _ _ => ?_
      refine setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Set.mem_Ioi.1 hμ).le
    exact hmono.trans (w243482.w837374 hh' hη w387727 (le_max_right n m) hP)
  rcases lt_trichotomy h 0 with hn | h0 | hp
  · rw [w872890 P h η]
    exact pos (-h) (neg_pos.2 hn)
  · subst h0
    rw [w445997 hP η]
    simp [w081091]
  · exact pos h hp

theorem w648149 {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → w189047} {m : ℕ} (hT : 1 ≤ sc.T) (hη : 0 < η) (w387727 : η ≤ 1 / 50)
    (ha : ∀ α, (a α).v364617 m 0 (w771498.w355499 η)) (ζ : ∀ α, w551197 w sc q ((a α).w321324 h η))
    (hζ : ∀ α, w648824.w464626 (ζ α)) (X : w131897 → ∀ _ : σ, ZMod q) (hX : w369767 X) :
    w225675 ((w889322.v361912 fun α => (ζ α).tow889322).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (w834876 (E := fun α ω => X ω α)).1 hX
  have w359042 : ∀ α, (ζ α).Y (fun o => X o α) ∈ w816920 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : w225675 ((w889322.v361912 fun α => (ζ α).tow889322).Y X) ^ 2 = ∑ α, w225675 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w648824.w662499.w448256 hBc.2 w359042 w359042
  have w857782 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have w038678 : ∀ α, w225675 ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).w803044 _ (hBc.1 α))).2
    have e2 := w210081 (n := sc.n) (h := h) hη w387727 (ha α)
    linarith
  rw [P]
  calc ∑ α, w225675 ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => w038678 α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end w788208

theorem w791862 {sc : w816080} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} {m : ℕ} (hη : 0 < η) (w387727 : η ≤ 1 / 100) (hT : 1 ≤ sc.T)
    (hg : w211475 η m g) (hε : 0 ≤ ε) (S : w908784 w sc h η σ₀ g q D R o ε lo U δ) :
    w117493 S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card σ₀) := by
  have w103363 : η ≤ 1 / 50 := by linarith
  have ha : ∀ α, (w189047.w225257 (g α)).v364617 m 0 (w771498.w355499 η) := fun α =>
    w788208.w726423 hη (fun k => hg.1 α k) (fun k => hg.2 α k)
  have hc : 0 ≤ Real.sqrt (Fintype.card σ₀) := Real.sqrt_nonneg _
  by_cases hX : ∃ X : w131897 → Box (fun _ : σ₀ => q), w369767 X
  · obtain ⟨X, hX⟩ := hX
    rw [w865476 _ X hX]
    have hn := S.st.w305471 X hX
    have hp := w788208.w648149 hT hη w103363 ha S.st.ζ S.st.good X hX
    have hp' : w225675 ((w889322.v361912 fun α => (S.st.ζ α).tow889322).Y X) ≤
        Real.sqrt (m + 1) * Real.sqrt (Fintype.card σ₀) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hp)
    have w881442 : w225675 (S.st.y.Y X) ≤ dist (S.st.y.Y X) ((w889322.v361912 fun α => (S.st.ζ α).tow889322).Y X) +
        w225675 ((w889322.v361912 fun α => (S.st.ζ α).tow889322).Y X) := by
      unfold w225675
      exact dist_triangle _ _ _
    nlinarith
  · have h0 : w117493 S.st.y = 0 := by
      unfold w117493
      rw [dif_neg hX]
    rw [h0]
    exact mul_nonneg (by positivity) hc

end w920300.v599355.w148757
