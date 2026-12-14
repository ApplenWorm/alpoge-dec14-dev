module
public import P.M33987
public import P.M48898
public import P.M43376
public import P.M47292
public import P.M11952
public import P.M15658
public import P.M69316
public import P.M83637
public import P.M47067
import P.M88122
import P.M07387
import P.M74183
import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466

theorem w778023 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (s : Finset σ) :
    w381257 s (fun _ => (0 : X)) = 0 := by
  unfold w381257
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, w903466.w360789]

namespace w169977

theorem w651903 (hR : w327258) : ∃ c : ℕ, ∀ (w : w178017) (sc sc' : w816080) (g : w566519) (Lp : ℕ)
    (t : v298554 g Lp) (L : w169977) (G₀ e₀ ε₀ : ℝ), L.w077896 c sc' g t G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (L.N : ℝ) → (L.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β → sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < L.n →
    Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T →
    ∀ (w611616 : ∀ r k, w.w223076 sc'.ω (L.w990750 k) sc'.n (t.trunc r).w321324 G₀ G₀ e₀ sc'.τ ε₀)
      (w473444 : ∀ r k, w.w223076 sc'.ω (L.M k) sc'.n (t.trunc r).w321324 G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k (X : w131897 → ZMod (L.w990750 k)), w369767 X → w225675 ((w611616 r k).Y X) ≤ 2 * √sc.T) →
    ∀ (n' : ℕ), L.n ≤ n' → n' ≤ 2 * L.b * L.n + L.b₀ → ∀ κ : ℝ, 0 ≤ κ → 16 * (L.n : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < L.n → -κ ≤ w530770 (w851296 w.A.tow058570 fun ω =>
          (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((w473444 (L.n - k) k).Y (w398963 (L.M k) (L.w641148 k)))) →
    w530770 (w851296 w.A.tow058570 fun ω =>
          (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ((w473444 L.n 0).Y (w398963 (L.M 0) (L.w641148 0))) ≤ 1 / (2 * sc.T) := by
  obtain ⟨c₁, w619423⟩ := w847816 hR
  obtain ⟨c₂, w800729⟩ := w272660 hR
  refine ⟨max (max c₁ c₂) 3, ?_⟩
  intro w sc sc' g Lp t L G₀ e₀ ε₀ hF hT' hN1 hN2 hβ w681963 w143865 hT w611616 w473444 w513829 n' hn hk κ hκ w544534 hpos
  have hF₁ : L.w077896 c₁ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hF₂ : L.w077896 c₂ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have w176862 : L.w077896 3 sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w912261 : (100 : ℝ) ≤ sc'.T := sc'.w487912
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ w857782 (by norm_num)
  have w814361 : 0 ≤ g.β := le_trans (by positivity) hβ
  have w094685 : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  obtain ⟨gc, w459300, w783857, w388665, w776505⟩ := L.w235487
  have hB := w619423 w sc' g Lp t L G₀ e₀ ε₀ hF₁ w611616 w473444
  have hS : ∀ j < L.N, dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • (gc j • L.w612997 w (fun r => (t.trunc r).w321324) w611616)))
      ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) ≤
      2 * L.n * g.β / sc'.T + 20 * L.n * sc'.e * g.β := fun j hj =>
    w800729 w sc' g Lp t (L.w466712 j hj) G₀ e₀ ε₀ (hF₂.w466712 j hj) w611616 (gc j) (fun k hk => (w783857 j hj).1 k hk)
  have hu3 : sc'.T ^ 3 ≤ (L.u : ℝ) := w176862.w990192
  have w075072 : (0 : ℝ) < L.u := lt_of_lt_of_le (by positivity) hu3
  have hx0 : 0 ≤ ((L.n : ℝ) + 2) / L.u := by positivity
  have w254762 : ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := by
    rw [div_le_iff₀ w075072]
    have h3 : (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 = sc'.T := by field_simp
    calc ((L.n : ℝ) + 2) ≤ sc'.T := hF.card_le
      _ = (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 := h3.symm
      _ ≤ (sc'.T ^ 2)⁻¹ * L.u := mul_le_mul_of_nonneg_left hu3 (by positivity)
  have hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2 := by
    refine le_trans w254762 ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have w517172 : 24 * (L.n : ℝ) ≤ sc.T := by
    have w772210 : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      have h0 := (Real.exp_pos 1).le
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := by gcongr
        _ ≤ 100 := by norm_num
    have w225177 : (4 : ℝ) ≤ L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
      have h1 : (100 : ℝ) ≤ (L.u : ℝ) := le_trans (by nlinarith) hu3
      have h2 : Real.log (L.u : ℝ) = L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
        simp [w169977.u, Real.log_pow]
      rw [← h2]
      exact le_trans w772210 (Real.log_le_log (by norm_num) h1)
    have w055743 : 6 * L.b * L.n ≤ 2 * L.b * L.n + L.b₀ := by nlinarith [L.w903563, L.w137423]
    have hlq : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_nonneg w094685
    have h1 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) =
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_pow _ _
    have h2 : ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) ≤
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast w055743) hlq
    have h3 : 24 * (L.n : ℝ) ≤ ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left w225177 (by positivity : (0 : ℝ) ≤ 6 * L.n)
      nlinarith
    linarith
  have w630199 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc'.T := le_trans hT hTT'
  have hcop := w014695 w sc' g t L w611616 w473444 hn hk w143865 gc w459300 w776505
    (fun j hj => w388665.1.comp fun x => x ⟨j, hj⟩) hκ hB hS hpos w630199 hu
  have hq : (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n) =
      (L.q₀ : ℕ) ^ (n' - L.n) * (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n') := by
    rw [← pow_add]; congr 1; omega
  have hY' : w369767 fun ω (j : Fin L.N) => ((((w459300 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) :=
    w388665.comp (w161426 fun _ => w051718 hq)
  have w549995 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
    rw [ZMod.card]
    refine le_trans ?_ hT
    push_cast
    exact Real.log_le_log (pow_pos (by linarith) _) (pow_le_pow_right₀ w094685 (by omega))
  have hvol : (w.A.pl L.q₀).w907786 ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) = 0 :=
    ((w.A.pl L.q₀).w453492 _ 0).2.1
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have w316566 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have hsum := w153340 w _ hvol (fun (j : Fin L.N) ω => ((((w459300 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) hY' (by positivity) w549995 hε w316566
    (fun j => hcop j j.2)
  have hX : w225675 (L.w612997 w (fun r => (t.trunc r).w321324) w611616) ≤ L.n * (2 * √sc.T) := by
    unfold w169977.w612997
    have h0 := w778023 (X := w.A.M.F) (Finset.range L.n)
    calc w225675 (w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (L.X k))
        = dist (w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (L.X k))
            (w381257 (Finset.range L.n) fun _ => (0 : w.A.M.F)) := by rw [h0]; rfl
      _ ≤ ∑ k ∈ Finset.range L.n, dist ((w611616 (L.n - k) k).Y (L.X k)) 0 := w121177 _ _ _
      _ ≤ ∑ _k ∈ Finset.range L.n, 2 * √sc.T :=
          Finset.sum_le_sum fun k hk => w513829 _ _ _ (L.w032374 (Finset.mem_range.1 hk))
      _ = L.n * (2 * √sc.T) := by simp
  have hD : dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) v887503.o ≤
      g.β * w225675 (L.w612997 w (fun r => (t.trunc r).w321324) w611616) := by
    rw [(w.A.pl L.q₀).w128974]
    calc w225675 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616).w219048
        ≤ w225675 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616) := w560912.w257955 (w.A.pl L.q₀).w136977 _
      _ = g.β * w225675 (L.w612997 w (fun r => (t.trunc r).w321324) w611616) := by
          rw [w903466.w889675, Real.coe_toNNReal _ w814361]
  have w960813 : w176568 (((L.n : ℝ) + 2) / L.u) sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have w224057 : sc.T ^ 12 ≤ sc'.T ^ 2 := by
      rw [hT', ← pow_mul]; exact pow_le_pow_right₀ w857782 (by norm_num)
    apply w101608 hx0 (by positivity) hu
    · calc ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := w254762
        _ ≤ (sc.T ^ 12)⁻¹ := inv_anti₀ (by positivity) w224057
        _ ≤ 2 * ((sc.T ^ 3)⁻¹) ^ 4 := by
            rw [inv_pow, ← pow_mul]
            have : (0 : ℝ) ≤ (sc.T ^ 12)⁻¹ := by positivity
            linarith
    · apply w067379 hx0 (by positivity)
      have := mul_le_mul_of_nonneg_right w254762 (sq_nonneg sc'.T)
      rwa [inv_mul_cancel₀ (by positivity)] at this
  have hF0 : 0 ≤ w176568 (((L.n : ℝ) + 2) / L.u) sc'.T := Real.sqrt_nonneg _
  exact w413707 w879478 hT' hN1 hN2 hβ w681963 (Nat.cast_nonneg _) w517172 w544534 hF0 w960813 dist_nonneg hX dist_nonneg hD
    le_rfl le_rfl hsum

end w169977
end w883580
