module

public import P.M05019
public import P.M36862
public import P.M58172
public import P.M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w627745

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {w : w883580.w178017}

private theorem w265809 (g : w566519) (i₀ kl w202795 : ℕ) :
    w820556.w019855 g i₀ kl w202795 = w920300.Filter.w019855 g i₀ kl w202795 := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.w890138.le)) g.w751549.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + w202795)
  unfold w820556.w019855 w920300.Filter.w019855
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, w566519.w158275, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

private theorem w923603 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {F M : ℝ} (Y : ∀ α, w889322 w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hY : ∀ α (Z : w131897 → Γ α), w369767 Z → w225675 ((Y α).Y Z) ≤ F) (X : w131897 → ∀ α, Γ α) (hX : w369767 X) :
    w225675 ((w889322.v361912 fun α => w889322.smul (c α) (Y α)).Y X) ≤ Fintype.card σ * (M * F) := by
  show w225675 (w381257 Finset.univ fun α => (c α) • (Y α).Y fun o => X o α) ≤ _
  refine (w920300.w739628.w346077 _ _).trans ?_
  have w111153 := ((w834876 (E := fun α o => X o α)).mp hX).1
  calc ∑ α, w225675 (c α • (Y α).Y fun o => X o α) ≤ ∑ _α : σ, M * F := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [w889675]
        exact mul_le_mul (hc α) (hY α _ (w111153 α)) (w603083 _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * F) := by simp

private theorem w112956 (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private theorem w134942 {sc : w816080} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.w514595 sc (Q i) a) {F : ℝ}
    (w513829 : ∀ i (Z : w131897 → ZMod (Q i)), w369767 Z → w225675 ((J i).Y Z) ≤ F) (v : v617641)
    (X : w131897 → w231710 (κ := κ) Q) (hX : w369767 X) :
    w225675 ((w117314 (κ := κ) J v).Y X) ≤ (Fintype.card (w536022 κ m) : ℝ) * (m * F) := by
  cases v with
  | some b =>
    exact w923603 (fun α : w536022 κ m => (J α.2).tow223076.tow889322) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => w112956 m α.2) (fun α Z w512847 => w513829 α.2 Z w512847) (fun o => v516095 b (X o))
      (v477383.w723595 (w322240 (w958524 b)) X hX)
  | none =>
    exact w923603 (fun α : w536022 κ m => (J (Fin.rev α.2)).tow223076.tow889322)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => w112956 m α.2)
      (fun α Z w512847 => w513829 (Fin.rev α.2) Z w512847) (fun o => w907778 (X o))
      (v477383.w723595 (w322240 w565681) X hX)

private theorem w115132 {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : w648824.w841544 sc)
    (J : w.w514595 sc q a) {X : w131897 → ZMod q} (hX : w369767 X) :
    w225675 (J.Y X) ^ 2 ≤ w081091 sc.n a a + 100 := by
  have h := w178017.w514595.w099495 w J hX
  obtain ⟨w857782, -, he⟩ := hT
  have w735590 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) w857782
  have w902941 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w857782
  have he1 : sc.e ≤ sc.T⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w902941 (by norm_num)
  have w251178 : sc.e * sc.T ≤ 1 := by
    calc sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right he1 w735590.le
      _ = 1 := inv_mul_cancel₀ w735590.ne'
  have h2 := (abs_le.mp h).2
  nlinarith

theorem w378455 {w : w883580.w178017} {sc sc' : w816080} {g : w566519} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl w202795 : ℕ} (hS : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795) (hT' : w648824.w841544 sc') (hn : sc'.n = m)
    (hϖ : (40 : ℝ) ≤ ϖ) (R' : ℕ) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))))
    (B : w131897 → w231710 (κ := κ) Q') (hB : w369767 B) :
    w225675 ((w453656 (κ := κ) ϖ R' K).Y B) ≤ Θ ^ 6 := by
  have hΘ := hS.w076532
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w041374 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.w823281
  have w156420 : w081091 sc'.n (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0)))
      (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))) ≤ Θ * Θ := by
    have h := w920300.w739628.w291413 (g := g) (m := sc'.n) (n := sc'.n) (i₀ := i₀) le_rfl hS.w585913
      hS.ε_pos hS.w421817 hS.w510850 hS.w875444
    rw [w265809] at h
    refine h.trans ?_
    rw [hn]
    exact mul_le_mul hm hS.w649033 (inv_nonneg.mpr hS.ε_pos.le) w423507
  have hK : ∀ i (Z : w131897 → ZMod (Q' i)), w369767 Z → w225675 ((K i).Y Z) ≤ 2 * Θ := by
    intro i Z w512847
    have h := w115132 hT' (K i) w512847
    have h0 := w603083 ((K i).Y Z)
    nlinarith
  have hcard : (Fintype.card (w536022 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    simp only [w536022, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hH : ∀ v (X : w131897 → w231710 (κ := κ) Q'), w369767 X → w225675 ((w117314 (κ := κ) K v).Y X) ≤ 4 * Θ ^ 4 := by
    intro v X hX
    refine (w134942 K hK v X hX).trans ?_
    have h1 : (m : ℝ) * (2 * Θ) ≤ Θ * (2 * Θ) := mul_le_mul_of_nonneg_right hm (by linarith)
    calc (Fintype.card (w536022 κ m) : ℝ) * (m * (2 * Θ)) ≤ (2 * Θ ^ 2) * (Θ * (2 * Θ)) :=
          mul_le_mul hcard h1 (by positivity) (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hC := w920300.w739628.w133355 w041374 R' (fun v => w117314 (κ := κ) K v) hH B hB
  have w469651 : w225675 ((w453656 (κ := κ) ϖ R' K).Y B) ≤ w225675 ((w966174 ϖ R' fun v => w117314 (κ := κ) K v).Y B) :=
    w920300.w739628.w930351 _ hB.1 ((w966174 ϖ R' fun v => w117314 (κ := κ) K v).fix B hB)
  have w777271 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
    rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
    linarith
  have w472762 : 1 ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
  have w911673 : Θ ^ 6 = Θ ^ 2 * Θ ^ 4 := by ring
  have w155282 : 10000 ≤ Θ ^ 2 := by nlinarith
  have h7 : 10000 * Θ ^ 4 ≤ Θ ^ 2 * Θ ^ 4 := mul_le_mul_of_nonneg_right w155282 (by linarith)
  linarith

end w920300.Filter.w627745
