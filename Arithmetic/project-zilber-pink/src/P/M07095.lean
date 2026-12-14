module
public import P.M61922
public import P.M30227
public import P.M85908
public import P.M30268

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580.w175431
open w357961 w357961.w080701 w357961.w903466

theorem w671789 {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] (L : κ → w131897 → ZMod q)
    (hL : w369767 fun ω k => L k ω) (Ω : κ → ℕ) :
    H (fun ω k => (L k ω).val / Ω k) ≤ Fintype.card κ * Real.log q := by
  have h1 : H (fun ω k => (L k ω).val / Ω k) ≤ H (fun ω k => L k ω) :=
    w899499 hL.1 (fun ω ω' h => by
      funext k
      have := congrFun h k
      simp only [this])
  refine h1.trans (le_of_eq ?_)
  rw [hL.H]
  simp [Fintype.card_fun, ZMod.card, Real.log_pow]

theorem w050158 {σ : Type} [Fintype σ] [DecidableEq σ] {N q : ℕ} [NeZero q] (L : σ × Fin N → w131897 → ZMod q)
    (hL : w369767 fun ω k => L k ω) (Ω : σ → ℕ) {z : ℝ} (hq : Real.log q ≤ z) :
    H (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) ≤ Fintype.card σ * N * z := by
  refine (w671789 L hL (fun k => Ω k.1)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem w931186 {A : v746865} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (t : ℝ≥0)
    (hS : ∀ k, (S k).v463997 = 0) (hF : F.v463997 = 0) : (w381257 Finset.univ S ⊞₂ t • F).v463997 = 0 := by
  rw [w560912.w115079, w560912.w064075, hF, mul_zero, add_zero]
  unfold w381257
  generalize (Finset.univ : Finset κ).toList = l
  induction l with
  | nil => exact w560912.w745794
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [w560912.w115079, hS i, ih, add_zero]

theorem w954044 (w : w178017) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) (r : ℝ≥0) {K z T T' N R δ : ℝ}
    {m : ℕ} (w523757 : H Z ≤ K * z) (hK1 : 1 ≤ K) (hK : K ≤ T * N) (w333658 : 0 ≤ z) (w650175 : z ≤ T) (hT : 100 ≤ T)
    (hN1 : 1 ≤ N) (hR1 : 1 ≤ R) (hT' : T' = T ^ 20) (hδ : δ = T'⁻¹) (hr1 : 1 ≤ (r : ℝ))
    (w367731 : (r : ℝ) ≤ 2 * T ^ 3) (hm : 2 ≤ m) :
    w.v090508 (r • w851296 w.A.tow058570 Z) ((N * R * T') ^ m) (r * (2000 * (Real.sqrt (K * z) + 2))) δ := by
  have w845572 : 0 ≤ K * z := mul_nonneg (by linarith) w333658
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (K * z) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsq : s ^ 2 = K * z := hs ▸ Real.sq_sqrt w845572
  have hM1 : 1 ≤ s + 1 := by linarith
  have w534046 : H Z ≤ (s + 1) ^ 2 := by nlinarith
  have w857782 : 1 ≤ T := by linarith
  have w783926 : 1 ≤ T' := by rw [hT']; exact one_le_pow₀ w857782
  have w082940 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact inv_le_one_of_one_le₀ w783926
  have hr0 : (0 : ℝ) < r := by linarith
  have hδr : 0 < δ / r := div_pos w082940 hr0
  have w018061 : δ / r ≤ 1 := (div_le_one hr0).mpr (hδ1.trans hr1)
  have hA := w178017.v090508.smul w (w443747 w w512847 hM1 hδr w018061 w534046) r
  refine w178017.v090508.mono w hA ?_ ?_ ?_
  · have hz' : K * z ≤ T * N * T := by
      have := mul_le_mul hK w650175 w333658 (by positivity)
      linarith
    have hsle : s ≤ K * z + 1 := by nlinarith
    have hM2 : (s + 1) ^ 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have e1 : (r : ℝ) * (10 * (s + 1) ^ 2 / (δ / r)) = 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' := by
      rw [hδ]; field_simp
    have w224057 : (160 : ℝ) ≤ T ^ 12 := le_trans (by nlinarith : (160 : ℝ) ≤ T ^ 2) (pow_le_pow_right₀ w857782 (by norm_num))
    have w975858 : 1 ≤ N * R * T' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hR1) w783926
    rw [e1]
    calc 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' ≤ 10 * (2 * T ^ 3) ^ 2 * (4 * T ^ 2 * N) * T' := by gcongr
      _ = (160 * T ^ 8) * (N * T') := by ring
      _ ≤ (N * T') * (N * T') := by
          have h : 160 * T ^ 8 ≤ N * T' := by
            rw [hT']
            calc 160 * T ^ 8 ≤ T ^ 12 * T ^ 8 := by gcongr
              _ = T ^ 20 := by ring
              _ ≤ N * T ^ 20 := le_mul_of_one_le_left (by positivity) hN1
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (N * R * T') ^ 2 := by
          rw [sq]
          have : N * T' ≤ N * R * T' := by
            have h := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ N)
            nlinarith
          exact mul_le_mul this this (by positivity) (by positivity)
      _ ≤ (N * R * T') ^ m := pow_le_pow_right₀ w975858 hm
  · exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp)

theorem w156876 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w933315 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem w954858 {A : v746865} {κ : Type} (s : Finset κ) (S : κ → A.M.F) :
    w225675 (w381257 s S) ≤ ∑ k ∈ s, w225675 (S k) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w156876 _ _).trans (add_le_add le_rfl ih)

theorem w217780 {A : v746865} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (r : ℝ≥0) {K z T : ℝ}
    (hS : ∀ k, w225675 (S k) ≤ 2 * Real.sqrt (2 * T)) (hF : w225675 F ^ 2 ≤ K * z) (hcard : (Fintype.card κ : ℝ) = K)
    (hK1 : 1 ≤ K) (w333658 : 0 ≤ z) (w650175 : z ≤ T) (hT : 100 ≤ T) (w367731 : (r : ℝ) ≤ 2 * T ^ 3)
    (w850081 : (w381257 Finset.univ S ⊞₂ (2 * r) • F).v463997 = 0) :
    w225675 (w381257 Finset.univ S ⊞₂ (2 * r) • F).w219048 ≤ 10 * T ^ 4 * K := by
  rw [w573395 w850081]
  have w857782 : 1 ≤ T := by linarith
  have hsum : ∑ k, w225675 (S k) ≤ K * (2 * Real.sqrt (2 * T)) := by
    calc ∑ k, w225675 (S k) ≤ ∑ _k : κ, 2 * Real.sqrt (2 * T) := Finset.sum_le_sum fun k _ => hS k
      _ = K * (2 * Real.sqrt (2 * T)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have w707094 : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have w040200 : 1 ≤ K * T := one_le_mul_of_one_le_of_one_le hK1 w857782
  have hFn : w225675 F ≤ K * T := by
    have h1 : K * z ≤ (K * T) ^ 2 := by
      have : K * z ≤ K * T := mul_le_mul_of_nonneg_left w650175 (by linarith)
      nlinarith
    exact (pow_le_pow_iff_left₀ (w603083 _) (by linarith) (by norm_num)).mp (hF.trans h1)
  have w828013 : (4 : ℝ) ≤ T ^ 3 := le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))
  have w216720 : 4 * T ≤ T ^ 4 := by
    calc 4 * T ≤ T ^ 3 * T := mul_le_mul_of_nonneg_right w828013 (by linarith)
      _ = T ^ 4 := by ring
  have hr0 : (0 : ℝ) ≤ r := r.2
  calc w225675 (w381257 Finset.univ S ⊞₂ (2 * r) • F) ≤ w225675 (w381257 Finset.univ S) + w225675 ((2 * r) • F) := w156876 _ _
    _ = w225675 (w381257 Finset.univ S) + 2 * r * w225675 F := by rw [w889675]; push_cast; ring
    _ ≤ K * (2 * (2 * T)) + 2 * (2 * T ^ 3) * (K * T) := by
        have h1 : w225675 (w381257 Finset.univ S) ≤ K * (2 * (2 * T)) :=
          (w954858 _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        have h2 : 2 * (r : ℝ) * w225675 F ≤ 2 * (2 * T ^ 3) * (K * T) :=
          mul_le_mul (by linarith) hFn (w603083 _) (by positivity)
        linarith
    _ = K * (4 * T) + 4 * T ^ 4 * K := by ring
    _ ≤ K * T ^ 4 + 4 * T ^ 4 * K := by gcongr
    _ ≤ 10 * T ^ 4 * K := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ T by linarith) 4]

end w883580.w175431
