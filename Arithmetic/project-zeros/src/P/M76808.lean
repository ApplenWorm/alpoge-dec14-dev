module

public import P.M00513
public import P.M23067
import P.M64312
import P.M34049
import P.M03106
import P.M67268
import P.M74183
import P.M89781
import P.M85479

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w740131

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

private theorem w556364 {S ε w452652 w053045 δ K : ℝ} (ω : v052466) (hS : 100 ≤ S) (hε : 1 / S ≤ ε)
    (hε₁ : ε ≤ 1) (hΛ : S ^ 10 ≤ ω.Λ) (w406622 : 0 ≤ w452652) (w491672 : 0 ≤ w053045) (hK0 : 0 ≤ K) (hRs : w452652 ≤ S)
    (hBs : w053045 ≤ S) (l : List w.A.M.F) (hl : ∀ x ∈ l, ∃ s, IsRat w.d s w452652 w053045 ∧ dist s x ≤ δ)
    (w633280 : (l.length : ℝ) * (w452652 + ε) ≤ S) (w894817 : (l.length : ℝ) * (w053045 + K) ≤ S)
    (hK : 10 ^ 4 * ((l.length : ℝ) * (w452652 + ε) + 1) * Real.log S ≤ K) :
    ∃ u, IsRat w.d u (l.length * (w452652 + ε)) (l.length * (w053045 + K)) ∧
      dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * (δ + ε) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  induction l with
  | nil => exact ⟨0, by simpa using IsRat.v665726 w.w727006, by simp⟩
  | cons x t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at w633280 w894817 hK ⊢
    have w846707 : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
    obtain ⟨s, hs, w361782⟩ := hl x (by simp)
    have w216465 : 10 ^ 4 * ((t.length : ℝ) * (w452652 + ε) + 1) * Real.log S ≤ K :=
      le_trans (by gcongr; nlinarith) hK
    obtain ⟨u', hu', hud⟩ := ih (fun y hy => hl y (by simp [hy])) (by nlinarith) (by nlinarith) w216465
    obtain ⟨u, hu, hd, -⟩ := w429240 w.w727006 ω hS hε hε₁ hRs (by nlinarith) hBs (by nlinarith) hΛ
      hs hu'
    refine ⟨u, hu.mono (by nlinarith) ?_, ?_⟩
    · have : 10 ^ 4 * (w452652 + (t.length : ℝ) * (w452652 + ε) + 1) * Real.log S ≤ K :=
        le_trans (by gcongr; nlinarith) hK
      nlinarith
    · simp only [List.foldr_cons]
      have h1 := w903466.w933315 s u' x (t.foldr (· ⊞₂ ·) 0)
      have h2 := dist_triangle u (s ⊞₂ u') (x ⊞₂ t.foldr (· ⊞₂ ·) 0)
      nlinarith

private theorem w798091 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : v617641) :
    v527728 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w177996 a.2 (w927692 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // w177996 a.2 (w927692 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((w927692 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [w177996]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [w177996] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w468996 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (v : v617641) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : w889322 w (∀ α, ZMod (q α))} {R D o : ℝ}
    (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1 ≤ S₁)
    (hD : D + (r + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : v542217 Y R D o) :
    v542217 (w822288 (q' := q') v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1)
      (D + (r + 1) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 1) * δ) := by
  intro X hX
  show w.v090508 (w667609 v ρ₀ Y X) _ _ _
  obtain ⟨ω, hΛ⟩ := hr.w644784
  have hS := hr.w414919
  have hS₁ := hr.w890057
  have w648064 := hr.w163366
  have w691027 := hr.w252365
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hr.w458423
  have hδ1 := hr.w922889
  have w401770 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg ρ₀
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w807230 : (0 : ℝ) ≤ S₁ := by linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have w669081 : S₁ ^ 2 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) w691027
  have w151943 : S₁ ≤ S₁ ^ 2 := by nlinarith
  have w707643 : S ≤ S ^ 2 := by nlinarith
  have w578794 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  have w107420 : (10 : ℝ) ^ 6 ≤ S₁ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hS₁ 4
    norm_num at this ⊢; linarith
  have w347471 : 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right w107420 (pow_nonneg w807230 2)
    calc 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 4 * S₁ ^ 2 := this
      _ = S₁ ^ 6 := by ring
  have w831488 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have w262360 : 0 ≤ Real.log S := by linarith
  have w147088 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w713722 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ w522544]
    have : 1 ≤ S₁ * δ := by
      have w578125 := hr.w458423
      rw [div_le_iff₀ (by linarith)] at w578125
      linarith
    have h2 := mul_le_mul_of_nonneg_left this w807230
    calc σ ≤ S₁ * 1 := by linarith
      _ ≤ S₁ * (S₁ * δ) := h2
      _ = S₁ ^ 2 * δ := by ring
  have w178860 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  set w452652 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  set w053045 := 2000 * (σ + 1) with hBs
  have w406622 : 0 ≤ w452652 := by rw [hRs]; positivity
  have w491672 : 0 ≤ w053045 := by rw [hBs]; linarith
  have w888838 : w053045 ≤ 4000 * S₁ := by rw [hBs]; linarith
  set T := S ^ 5 with hT
  set ε := 1 / T with hε
  have w216720 : 10 ^ 6 * S ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_right w578794 (pow_nonneg hS0 2)
    calc 10 ^ 6 * S ^ 2 ≤ S ^ 3 * S ^ 2 := this
      _ = T := by rw [hT]; ring
  have w879478 : 100 ≤ T := by linarith
  have w827815 : T ^ 10 ≤ ω.Λ := by
    rw [hT, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεδ : 2 * ε ≤ δ := by
    have h1 : 2 * ε ≤ 1 / S := by
      rw [hε, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact h1.trans ((one_div_le_one_div_of_le (by linarith) w648064).trans hr.w458423)
  have w316566 : ε ≤ 1 := by linarith
  have w420806 : Real.log T = 5 * Real.log S := by rw [hT, Real.log_pow]; norm_num
  set K := 10 ^ 4 * (S₁ + 1) * Real.log T with hK
  have w283677 : S₁ * Real.log S ≤ S₁ ^ 2 * Real.log S := mul_le_mul_of_nonneg_right w151943 w262360
  have hK0 : 0 ≤ K := by rw [hK, w420806]; positivity
  have w090739 : K ≤ 10 ^ 5 * (S₁ * Real.log S) := by
    have h1 : Real.log S ≤ S₁ * Real.log S := le_mul_of_one_le_left w262360 (by linarith)
    rw [hK, w420806]; linarith
  have w825365 : K ≤ 10 ^ 5 * S ^ 2 := by
    have h1 : S₁ * Real.log S ≤ S * S := mul_le_mul (by linarith) w147088 w262360 hS0
    have h2 : S * S = S ^ 2 := by ring
    linarith
  have hu : w369767 fun o => w177996 (X o).2 (w927692 v (lift (X o).1)) := hX.comp (w798091 v)
  obtain ⟨y₀, hy₀, hd₀⟩ := h _ hu
  have w221876 : 0 ≤ R := v155653.IsRat.w046131 hy₀
  have hrR : (0 : ℝ) ≤ r * w452652 := mul_nonneg hr0 w406622
  have w887066 : (0 : ℝ) ≤ ρ₀ * w452652 := mul_nonneg w401770 w406622
  have w073973 : R + (r * w452652 + ρ₀ * w452652 + w452652) + r + 1 ≤ S₁ := by
    have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * w452652 + ρ₀ * w452652 + w452652 := by rw [hRs]; ring
    linarith
  have hrε : r * ε ≤ r := mul_le_of_le_one_right hr0 w316566
  have w991719 : (r : ℝ) * (w452652 + ε) = r * w452652 + r * ε := by ring
  have w252435 : (r : ℝ) ≤ S₁ := by linarith
  have w878655 : (ρ₀ : ℝ) ≤ S₁ := by linarith
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have w775326 : H (fun o => (X o).2) ≤ σ ^ 2 := by
    refine (w883580.w340130 hL2).trans (le_trans (le_of_eq ?_) hH)
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rfl
  have w916062 : ∀ i, H (fun o => w242337 i (X o).2) ≤ σ ^ 2 := fun i =>
    (w899499 hL2 (fun a b hab => by simp only [hab])).trans w775326
  obtain ⟨s₀, hs₀, w119886, -⟩ := w254753 w.w727006 hL2 hσ w522544 hδ1 w775326
  have w789047 : (r : ℝ) * (w053045 + K) ≤ 2 * 10 ^ 5 * S ^ 2 := by
    have h1 : w053045 + K ≤ 2 * 10 ^ 5 * (S₁ * S) := by
      have h2 : S₁ * Real.log S ≤ S₁ * S := mul_le_mul_of_nonneg_left w147088 w807230
      have h3 : S₁ ≤ S₁ * S := le_mul_of_one_le_right w807230 (by linarith)
      linarith
    calc (r : ℝ) * (w053045 + K) ≤ S₁ * (2 * 10 ^ 5 * (S₁ * S)) :=
          mul_le_mul w252435 h1 (by positivity) w807230
      _ = 2 * 10 ^ 5 * (S₁ ^ 2 * S) := by ring
      _ ≤ 2 * 10 ^ 5 * (S * S) := by gcongr
      _ = 2 * 10 ^ 5 * S ^ 2 := by ring
  have w894817 : (r : ℝ) * (w053045 + K) ≤ T := by linarith
  have hlen : ((((Finset.range r).toList.map
      (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2)).length : ℕ) : ℝ) = r := by
    rw [List.length_map, Finset.length_toList, Finset.card_range]
  have w424023 := w556364 (w := w) (δ := δ) (K := K) ω w879478 (le_of_eq hε.symm) w316566 w827815
    w406622 w491672 hK0 (by linarith) (by linarith)
    ((Finset.range r).toList.map (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2))
    (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨s, hs, w361782, -⟩ := w254753 w.w727006 (hX.1.comp fun a => w242337 i a.2) hσ w522544 hδ1 (w916062 i)
      exact ⟨s, hs, w361782⟩)
    (by rw [hlen]; linarith) (by rw [hlen]; exact w894817)
    (by rw [hlen, hK]; gcongr; all_goals linarith)
  rw [hlen] at w424023
  obtain ⟨u₁, hu₁, w333830⟩ := w424023
  have w994217 := IsRat.smul w.w727006 hs₀ ρ₀
  have w759598 : (ρ₀ : ℝ) * w053045 ≤ 4000 * S := by
    have h1 := mul_le_mul w878655 w888838 w491672 w807230
    have h2 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
    linarith
  obtain ⟨w188269, hu₂, w178730, -⟩ := w429240 w.w727006 ω w879478 (le_of_eq hε.symm) w316566 (by linarith)
    (by linarith) w894817 (by linarith) w827815 hu₁ w994217
  have hb1 : 10 ^ 4 * (r * (w452652 + ε) + ρ₀ * w452652 + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hb2 : 10 ^ 4 * (R + (r * (w452652 + ε) + ρ₀ * w452652 + ε) + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have w800344 : r * (w053045 + K) + ρ₀ * w053045 + K ≤ T := by linarith
  have w432260 : D ≤ T := by
    have : 0 ≤ (r + 1) * S₁ ^ 6 * Real.log S := by positivity
    linarith
  obtain ⟨u₃, hu₃, w123449, -⟩ := w429240 w.w727006 ω w879478 (le_of_eq hε.symm) w316566 (by linarith)
    (by linarith) w432260 (by linarith) w827815 hy₀ hu₂
  refine ⟨u₃, hu₃.mono ?_ ?_, ?_⟩
  · have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * w452652 + ρ₀ * w452652 + w452652 := by rw [hRs]; ring
    rw [this]
    linarith
  · have hA1 : w053045 + K ≤ S₁ ^ 6 * Real.log S := by
      have h1 : S₁ ≤ S₁ * Real.log S := le_mul_of_one_le_right w807230 w831488
      have h2 := mul_le_mul_of_nonneg_right w347471 w262360
      linarith
    have hA2 : ρ₀ * w053045 + 2 * K ≤ S₁ ^ 6 * Real.log S := by
      have h1 := mul_le_mul w878655 w888838 w491672 w807230
      have h3 : S₁ ^ 2 ≤ S₁ ^ 2 * Real.log S := le_mul_of_one_le_right (by positivity) w831488
      have h2 := mul_le_mul_of_nonneg_right w347471 w262360
      have h4 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
      have h5 : 0 ≤ S₁ ^ 2 * Real.log S := by positivity
      linarith
    have w427030 := mul_le_mul_of_nonneg_left hA1 hr0
    linarith
  · have h1 := w903466.w933315 y₀ w188269 (Y.Y fun o => w177996 (X o).2 (w927692 v (lift (X o).1)))
      (w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2) ⊞₂
        ρ₀ • w851296 w.A.tow058570 fun o => (X o).2)
    have h2 := w903466.w933315 u₁ (ρ₀ • s₀)
      (w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2))
      (ρ₀ • w851296 w.A.tow058570 fun o => (X o).2)
    rw [w903466.v039638] at h2
    have h3 := mul_le_mul_of_nonneg_left w119886 w401770
    have h4 := dist_triangle u₃ (y₀ ⊞₂ w188269) ((Y.Y fun o => w177996 (X o).2 (w927692 v (lift (X o).1))) ⊞₂
      (w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2) ⊞₂
        ρ₀ • w851296 w.A.tow058570 fun o => (X o).2))
    have h5 := dist_triangle w188269 (u₁ ⊞₂ ρ₀ • s₀)
      (w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2) ⊞₂
        ρ₀ • w851296 w.A.tow058570 fun o => (X o).2)
    have hbF : w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2) =
        ((Finset.range r).toList.map (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2)).foldr
          (· ⊞₂ ·) 0 := rfl
    rw [← hbF] at w333830
    have w911673 := mul_le_mul_of_nonneg_left hεδ hr0
    have h7 : 0 ≤ (r : ℝ) * δ := mul_nonneg hr0 w522544.le
    have w376869 : 0 ≤ (ρ₀ : ℝ) * δ := mul_nonneg w401770 w522544.le
    show dist u₃ ((Y.Y fun o => w177996 (X o).2 (w927692 v (lift (X o).1))) ⊞₂
      (w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2) ⊞₂
        ρ₀ • w851296 w.A.tow058570 fun o => (X o).2)) ≤ _
    linarith

end w920300.v173046.w740131
