import P.M97857
import P.M89388

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val NumberField
open scoped Classical NNReal

theorem w472026 (hp : v010040.w110534) {K : Type} [Field K] [Algebra w687479 K] {g n₀ n₁ N₀ m s r : ℕ}
    {X : Frame w687479 K} {b : Fin s → w687479} {e : ∀ w, Fin (dim g w) → K} {u : Fin r → Fin s → w687479}
    {ε ε' A A' : ℝ} (h : w076759 g n₀ n₁ N₀ m X b e u ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    w076759 g n₀ n₁ N₀ m X b e u ε' A' := by
  intro f hf
  obtain ⟨Z, w512847⟩ := h f hf
  refine ⟨Z, fun E _ _ _ T c q hh y l w459613 hc hq hu hy hl hpd hinf hfin => ?_⟩
  have h0 : 0 ≤ hh := (w552000 hp _).trans hq
  have hE : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  exact (w512847 E T c q hh y l w459613 hc hq hu hy hl hpd hinf hfin).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_right hε h0)) hE))

theorem w989083 : w392510 := by
  intro hp w652731 h2 g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h0, h1, w170498, A, hA⟩ := h2 g n hg
  obtain ⟨w751243, w985211, w539986⟩ := w652731 g ((N₀ + 1) ^ 2)
  refine ⟨n₀, n₁, N₀, max A₀ 0 + w751243 * max A₀ 0 + 1, h0, h1, w170498,
    fun m s n' p ε => w751243 + A m s n' p (min ε 1), ?_⟩
  intro F K _ _ _ _ _ _ C w333139
  obtain ⟨X, s, b, e, V, hS, hH, hM⟩ := hA F K C w333139
  have w152520 : 0 ≤ C.H + 1 := by have := w552000 hp (fun m : C.G.support => C.G.coeff m); unfold w209440.H; linarith
  have hB : 0 ≤ max A₀ 0 := le_max_right _ _
  have hBA : A₀ ≤ max A₀ 0 + w751243 * max A₀ 0 + 1 := by
    have := le_max_left A₀ 0; have := mul_nonneg w985211 hB; linarith
  have hV : V ≤ w751243 * (ht b + 1) := w539986 K X s b V hS.branch ((w576804 hS.card 1).2 _ le_rfl) hH
  have hb : ht b ≤ max A₀ 0 * (C.H + 1) :=
    hS.height.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) w152520)
  have hF : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  obtain ⟨M, w646646, w138088, w509288⟩ := hS.w305471
  refine ⟨X, s, b, e, ⟨hS.branch, hS.card, hS.ne, hS.w050415, hS.rat,
    hS.height.trans (mul_le_mul_of_nonneg_right hBA w152520),
    ⟨M, w646646, w138088.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBA w152520) hF), w509288⟩⟩,
    fun m hm r n' p u hu ε hε => ?_⟩
  have key : V + min ε 1 * (C.H + 1) + A m s n' p (min ε 1) ≤
      (max A₀ 0 + w751243 * max A₀ 0 + 1) * (C.H + 1) + (w751243 + A m s n' p (min ε 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hb w985211
    have e2 := mul_le_mul_of_nonneg_right (min_le_right ε 1) w152520
    have w694113 := mul_nonneg hB w152520
    nlinarith
  exact w472026 hp (hM m hm r n' p u hu (min ε 1) (lt_min hε one_pos)) (min_le_left _ _) key

end w439130.w893729.v999155
