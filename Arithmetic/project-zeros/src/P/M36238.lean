module

public import P.M05019
public import P.M28065
public import P.M03709
public import P.M71475
public import P.M51800
public import P.M34272
public import P.M46757
public import P.M14048

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w678738

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w439081 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (h : Θ ^ 10000 ≤ T) : Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ 10000 := by positivity
  have e : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
    rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul (by linarith),
      show ((10000 : ℕ) : ℝ) * (1 / 2000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← e]
  exact Real.rpow_le_rpow h0 h (by norm_num)

theorem w331347 {Θ : ℝ} (hΘ : 4 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have w747348 : Θ + 1 ≤ 2 * Θ := by linarith
  have w583709 : 1 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
  have w423507 : 0 ≤ Θ := by linarith
  calc Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
    _ = 4 * Θ ^ 4 := by ring
    _ ≤ Θ * Θ ^ 4 := by gcongr
    _ = Θ ^ 5 := by ring

theorem w956413 (v : v617641) : (w364621 v : ℝ) ≤ 4 := by
  cases v with
  | none => simp [w364621]
  | some a => simp [w364621]; norm_num

theorem w697944 (i : Fin 3) :
    w071925 i = some (-1) ∨ w071925 i = some (-2) ∨ w071925 i = none := by
  fin_cases i <;> simp [w071925]

theorem w328533 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (hinj : Function.Injective (w877402 𝓔 N))
    {w223642 Θ : ℝ} (w279686 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (w463900 : Real.log w223642 ≤ Θ ^ 2) (hΘ : 4 ≤ Θ)
    (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) :
    Real.log (Fintype.card (w799124 𝓔 N)) ≤ (2 * Θ ^ 2) ^ 2 := by
  set w682062 : ℝ := max w223642 1 with w073579
  have h1 : (1 : ℝ) ≤ w682062 := le_max_right _ _
  have hc := w920300.w739628.w112297 𝓔 hinj (w223642 := w682062) (fun x α => (w279686 x α).trans (le_max_left _ _))
    (by linarith)
  have w031247 : Real.log w682062 ≤ Θ ^ 2 := by
    rcases le_total w223642 1 with h | h
    · rw [w073579, max_eq_right h, Real.log_one]; positivity
    · rw [w073579, max_eq_left h]; exact w463900
  have w491648 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have w317100 : Real.log (2 * w682062 + 1) ≤ 2 + Θ ^ 2 := by
    have a : Real.log (2 * w682062 + 1) ≤ Real.log (3 * w682062) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    linarith
  have hpos : 0 ≤ Real.log (2 * w682062 + 1) := Real.log_nonneg (by linarith)
  have w428159 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have w619423 : Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ (2 * Θ ^ 2) ^ 2 := by
    have w747348 : Θ + 1 ≤ 2 * Θ := by linarith
    have w583709 : 2 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have w423507 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
      _ = (2 * Θ ^ 2) ^ 2 := by ring
  have hlc : Real.log (Fintype.card (w799124 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * w682062 + 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (w799124 𝓔 N)) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have := Real.log_le_log (by exact_mod_cast h0) hc
      rw [Real.log_pow] at this
      push_cast at this
      exact this
  calc Real.log (Fintype.card (w799124 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * w682062 + 1) := hlc
    _ ≤ Θ * (Θ + 1) * (2 + Θ ^ 2) := mul_le_mul w428159 w317100 hpos (by positivity)
    _ ≤ (2 * Θ ^ 2) ^ 2 := w619423

theorem w120415 {w : w883580.w178017} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ))
    (hinj : Function.Injective (w877402 𝓔 N)) {w223642 Θ : ℝ} (w279686 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642)
    (w463900 : Real.log w223642 ≤ Θ ^ 2) (hΘ : 4 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (v : v617641)
    (X : w131897 → w799124 𝓔 N) (hX : w369767 X) :
    w225675 ((v211162 (w := w) m v (w877402 𝓔 N)).Y X) ≤ 2 * Θ ^ 3 := by
  refine (w920300.w739628.w730528 v (w877402 𝓔 N) X hX).trans ?_
  have hs : √(Real.log (Fintype.card (w799124 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Θ ^ 2 by positivity)]
    exact Real.sqrt_le_sqrt (w328533 𝓔 hinj w279686 w463900 hΘ hκ hm)
  calc (m : ℝ) * √(Real.log (Fintype.card (w799124 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
        mul_le_mul hm hs (Real.sqrt_nonneg _) (by linarith)
    _ = 2 * Θ ^ 3 := by ring

theorem w957804 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 1 ≤ (ϖ : ℝ)) (R : ℕ) (θ : ℝ≥0)
    (z : v617641 → w889322 w Γ) {F : ℝ} (hF : 0 ≤ F) (hz : ∀ v (X : w131897 → Γ), w369767 X → w225675 ((z v).Y X) ≤ F) :
    v477383.w117493 (v477383.w145985 θ (w966174 ϖ R z)) ≤ 12 * F + 72 := by
  by_cases hX : ∃ X : w131897 → Γ, w369767 X
  · obtain ⟨X, w815779⟩ := hX
    rw [v477383.w865476 _ X w815779]
    have w845218 : 0 < ϖ := by rw [← NNReal.coe_pos]; linarith
    have h1 := w920300.w739628.w936948 (w := w) θ w815779.1 ((w966174 ϖ R z).fix X w815779)
    have h2 := w920300.w739628.w728592 w845218 R z hz X w815779
    have h3 : 2 / (ϖ : ℝ) ≤ 2 := div_le_self (by norm_num) hϖ
    have h4 : 22 / (ϖ : ℝ) ≤ 22 := div_le_self (by norm_num) hϖ
    exact h1.trans (by linarith)
  · unfold v477383.w117493
    rw [dif_neg hX]
    linarith

end w920300.Filter.w678738

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w244910 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : w816080, w579524 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], w518834 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, w223642 * (g.β * sc.T) ^ c ≤ Q' i) →
    ∀ K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))),
      Le (w345773 (𝓔 := 𝓔) (N := N) (Q := Q') 1) (w453656 (κ := κ) ϖ R' K) (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C * w648824.v670591 sc 5) ∧
        v477383.w117493 (w453656 (κ := κ) ϖ R' K) ≤ Θ ^ C ∧ v477383.w117493 (w204465 (w := w) 𝓔 N ϖ R) ≤ Θ ^ C := by
  obtain ⟨c0, h0⟩ := w391926
  obtain ⟨ch, hh⟩ := w920300.Filter.w000674.w999336
  refine ⟨8, c0 + ch + 10000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 R hR1 w043364 R' w313588 w062886 sc' w745764 hω hT hG hn
    Q' _ w764736 w757490 w645416 K
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.w823281
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w671688 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by omega)) hS.w241964
  have w717338 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by omega)) hS.w241964
  have w648977 : (250 : ℝ) ≤ sc.T := by nlinarith
  have hβ : sc.T ^ (c0 + ch + 10000) ≤ g.β := hE.w654594.2.2.2.1
  have w944431 : sc.T ^ 2 ≤ sc.T ^ (c0 + ch + 10000) := pow_le_pow_right₀ w857782 (by omega)
  have w263270 : (2 / 5 : ℝ) * g.β ≤ ϖ := by
    rw [hS.w631386]
    have := le_mul_of_one_le_right g.w751549.le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.w890138.le))
    linarith
  have w070453 : 100 * sc.T ≤ (ϖ : ℝ) := by
    have : 250 * sc.T ≤ sc.T ^ 2 := by rw [sq]; nlinarith
    linarith
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w041374 : 0 < ϖ := by rw [← NNReal.coe_pos]; exact w845218
  have w783453 : (1 : ℝ) ≤ ϖ := by linarith
  have w032394 : ∀ k, w648824.v670591 sc' k = w648824.v670591 sc k := fun k => by unfold w648824.v670591; rw [hT]
  have w813904 : 1 ≤ g.β * sc.T := hE.w430472
  have w428159 : (κ : ℝ) * (m + 1) * (1 + Real.log w223642) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
    rw [hT]
    have a0 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
    have a2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
    calc (κ : ℝ) * (m + 1) * (1 + Real.log w223642) ≤ κ * (m + 1) * (1 + Θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) a0
      _ ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ Θ ^ 5 := w678738.w331347 (by linarith)
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := w678738.w439081 w650868 w671688
  have w507204 : w518834 ((g.β * sc'.T) ^ c0) Q' := by
    rw [hT]; exact w764736.mono (pow_le_pow_right₀ w813904 (by omega))
  have w823810 : ∀ i, Real.log (Q' i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by rw [hT]; exact w757490 i
  have hb : |((1 : ℤ) : ℝ)| * w223642 * (g.β * sc'.T) ^ c0 ≤ Q' (Fin.last m) := by
    rw [hT, Int.cast_one, abs_one, one_mul]
    have hq := w645416 (Fin.last m)
    rcases le_total 0 w223642 with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 (by omega)) h) hq
    · nlinarith [pow_nonneg (show (0 : ℝ) ≤ g.β * sc.T by linarith) c0,
        (Nat.cast_nonneg (Q' (Fin.last m)) : (0 : ℝ) ≤ (Q' (Fin.last m) : ℝ))]
  have w649543 : ∀ i : Fin 3, Le (w345773 (𝓔 := 𝓔) (N := N) (Q := Q') 1)
      (w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) K (w071925 i)))
      (w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N))) (4 * w648824.v670591 sc 5) := by
    intro i
    have h := h0 w sc' g (w745764.mono (by omega)) 𝓔 w223642 w279686 w428159 Q' w507204 w823810 1 hb sc'.n
      (w019855 g i₀ kl w202795) K (w071925 i) (w678738.w697944 i)
    rw [w032394] at h
    exact Le.v558824 (v477383.w196144 h _)
      (mul_le_mul_of_nonneg_right (w678738.w956413 _) (w354834 sc 5))
  have hξ : ∀ i : Fin 3, v477383.w790130 (w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) K (w071925 i))) (R' / ϖ)
      (w648824.v670591 sc 2) := by
    intro i
    have h := hh w sc' g (w745764.mono (by omega)) Θ hΘ
      (by rw [hT]; exact le_trans (pow_le_pow_right₀ w650868 (by omega)) hS.w241964)
      κ m hS.w562341 hm hκ ϖ R' (by rw [hT]; linarith) (by rw [hG]; exact w313588) Q' _ K (w071925 i)
    rwa [w032394] at h
  have hy : ∀ i : Fin 3, v477383.w790130 (w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N)))
      (R / ϖ) (w648824.v670591 sc 2) := by
    intro i
    have h := w920300.w098372.w035717 (w := w) (by omega) hS hinj w279686 w594416 hR1 w845218 hT (w071925 i)
    rwa [w032394] at h
  have w459568 := v477383.w322387 w999859 w920300.w739628.w329723 (by norm_num) w041374
    (ξ := fun i => w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) K (w071925 i)))
    (y := fun i => w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N))) w649543 hξ hy
  have hfin := v477383.w920738 (v477383.w196144 w459568 3) (5 * m)
  have hδ : ((3 : ℝ≥0) : ℝ) * (4 * w648824.v670591 sc 5 + 20 * w648824.v670591 sc 2 + 100 / (ϖ : ℝ)) ≤
      Θ ^ 8 * w648824.v670591 sc 5 := by
    have e2 : w648824.v670591 sc 2 ≤ w648824.v670591 sc 5 :=
      ((w345579 sc 2).trans (w345579 sc 3)).trans (w345579 sc 4)
    have e0 := w354834 sc 5
    have einv : 1 / sc.T ≤ w648824.v670591 sc 5 := by
      unfold w648824.v670591
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w058858 : 100 / (ϖ : ℝ) ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ w845218 w404670]; linarith
    have w970321 : (75 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ w650868 (by norm_num))
    push_cast
    nlinarith
  have w637725 : Le (w345773 (𝓔 := 𝓔) (N := N) (Q := Q') 1) (w453656 (κ := κ) ϖ R' K) (w204465 (w := w) 𝓔 N ϖ R)
      (Θ ^ 8 * w648824.v670591 sc 5) := Le.v558824 hfin hδ
  have w212805 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ w650868
  have w134156 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have w428898 : Θ ^ 8 = Θ ^ 3 * Θ ^ 5 := by ring
  have w499153 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ w650868 (by norm_num)
  have hk := mul_le_mul_of_nonneg_right w134156 (by positivity : (0 : ℝ) ≤ Θ ^ 5)
  have w303335 : v477383.w117493 (w453656 (κ := κ) ϖ R' K) ≤ Θ ^ 8 := by
    refine (w678738.w957804 w783453 R' (5 * m) (fun v => w117314 (κ := κ) K v) (F := Θ ^ 5)
      (by positivity) (fun v X hX => w678738.w178351 hS w745764.w350050 hn K v X hX)).trans ?_
    rw [w428898]; norm_num at hk; linarith
  have w247376 : v477383.w117493 (w204465 (w := w) 𝓔 N ϖ R) ≤ Θ ^ 8 := by
    refine (w678738.w957804 w783453 R (5 * m) (fun v => v211162 (w := w) m v (w877402 𝓔 N))
      (F := 2 * Θ ^ 3) (by positivity)
      (fun v X hX => w678738.w120415 𝓔 hinj w279686 w594416 (by linarith) hκ hm v X hX)).trans ?_
    rw [w428898]; norm_num at hk; linarith
  exact ⟨w637725, w303335, w247376⟩

end w920300.Filter
