module
public import P.M08298
import P.M64312
import P.M34049
import P.M46911
import P.M30227
import P.M94734
import P.M70893
import P.M74183
import P.M26422
import P.M77798

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

structure w142918 (S S₁ δ : ℝ) : Prop where
  w414919 : 100 ≤ S
  w890057 : 10 ^ 9 ≤ S₁
  w163366 : S₁ ≤ S
  w252365 : S₁ ^ 8 ≤ S
  w458423 : 1 / S₁ ≤ δ
  w922889 : δ ≤ 1
  w644784 : ∃ ω : v052466, S ^ 140 ≤ ω.Λ

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem w975957 {y : w889322 w Γ} {R R' D D' o o' : ℝ} (h : v542217 y R D o) (hR : R ≤ R') (hD : D ≤ D')
    (ho : o ≤ o') : v542217 y R' D' o' := by
  exact fun X hX => w178017.v090508.mono _ (h X hX) hR hD ho

theorem w272972 {f : Γ' → Γ} (hf : v527728 f) {y : w889322 w Γ} {R D o : ℝ} (h : v542217 y R D o) :
    v542217 (v663963 f hf y) R D o := by
  exact fun X hX => h _ (w723595 hf X hX)

theorem w949402 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (c : ℝ≥0) (hc : (c : ℝ) ≤ S₁) {y : w889322 w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (y.smul c) (c * R + δ) (c * D + S₁ ^ 6 * Real.log S) (c * o + δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  have w522544 : 0 < δ := lt_of_lt_of_le (by have := hr.w890057; positivity) hr.w458423
  have w463900 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.w414919])
  have w911673 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (pow_nonneg (by linarith [hr.w890057]) 6) w463900
  refine ⟨c • r, (IsRat.smul w.w727006 hr' c).mono (by linarith) (by linarith), ?_⟩
  show dist (c • r) (c • y.Y X) ≤ c * o + δ
  rw [w903466.v039638]
  have := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg c)
  linarith

theorem w927296 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (φ : Γ → Θ) {σ : ℝ}
    (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁) (hH : ∀ X : w131897 → Γ, w369767 X → H (fun o => φ (X o)) ≤ σ ^ 2) {y : w889322 w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (w062687 ρ φ y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 1) * δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  obtain ⟨ω, hΛ⟩ := hr.w644784
  have hS := hr.w414919
  have hS₁ := hr.w890057
  have w648064 := hr.w163366
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hr.w458423
  have hδ1 := hr.w922889
  have w463900 : 0 < Real.log S := Real.log_pos (by linarith)
  have w512847 : Loc fun o => φ (X o) := hX.1.comp φ
  obtain ⟨s, hs, w361782, -⟩ := w254753 w.w727006 w512847 hσ w522544 hδ1 (hH X hX)
  have w401770 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have w713722 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ w522544]
    have : 1 ≤ S₁ * δ := by
      have w578125 := hr.w458423
      rw [div_le_iff₀ (by linarith)] at w578125
      linarith
    nlinarith
  have hln : Real.log (σ / δ) ≤ S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) w522544)).trans (by linarith)
  have w178860 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  set w452652 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have w406622 : 0 ≤ w452652 := by positivity
  have w889510 : ρ * w452652 ≤ 40 * S₁ ^ 4 := by
    have h1 : w452652 ≤ 20 * S₁ * (1 + S₁ ^ 2) := by
      rw [hRs]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc ρ * w452652 ≤ S₁ * (20 * S₁ * (1 + S₁ ^ 2)) := mul_le_mul hρ h1 w406622 (by linarith)
      _ ≤ 40 * S₁ ^ 4 := by nlinarith
  have w759598 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) := mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have w383785 : 100 ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
  have w224482 : S₁ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by linarith) w648064 4
  have w960199 : 100 * S ^ 4 ≤ S ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ S by linarith) 4]
  have w886785 : S ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) ≤ S by linarith) 4]
  have hinv : 1 / S ^ 5 ≤ δ := by
    refine le_trans ?_ hr.w458423
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have w827815 : (S ^ 5) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have w348618 : D ≤ S ^ 5 := by linarith
  obtain ⟨u, hu, hud, -⟩ := w429240 w.w727006 ω w383785 hinv hδ1 (by linarith) (by nlinarith) w348618
    (by nlinarith) w827815 hr' (IsRat.smul w.w727006 hs ρ)
  have w518418 : Real.log (S ^ 5) = 5 * Real.log S := by rw [Real.log_pow]; norm_num
  rw [w518418] at hu
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * w452652 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h3 : (1 : ℝ) ≤ S₁ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ * 1 := by ring
        _ ≤ S₁ * S₁ ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = S₁ ^ 4 := by ring
    have hR1 : R + ρ * w452652 + 1 ≤ 42 * S₁ ^ 4 := by linarith
    have w239942 : 1 ≤ Real.log S := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have w262360 : 0 ≤ Real.log S := by linarith
    have hA : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 * Real.log S :=
      w759598.trans (le_mul_of_one_le_right (by positivity) w239942)
    have hB : 10 ^ 4 * (R + ρ * w452652 + 1) * (5 * Real.log S) ≤ 10 ^ 4 * (42 * S₁ ^ 4) * (5 * Real.log S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) (by linarith)
    have h2 : (10 : ℝ) ^ 18 ≤ S₁ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hS₁ 2
      norm_num at this ⊢
      linarith
    have w777271 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have w911673 : (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
        _ = S₁ ^ 6 := by ring
    have hC : 4000 * S₁ ^ 2 + 10 ^ 4 * (42 * S₁ ^ 4) * 5 ≤ S₁ ^ 6 := by linarith
    have w686387 := mul_le_mul_of_nonneg_right hC w262360
    have hfin : ρ * (2000 * (σ + 1)) + 10 ^ 4 * (R + ρ * w452652 + 1) * (5 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
      nlinarith
    linarith
  · show dist u (y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) ≤ o + (2 * ρ + 1) * δ
    have h1 := w903466.w933315 r (ρ • s) (y.Y X) (ρ • w851296 w.A.tow058570 fun o => φ (X o))
    rw [w903466.v039638] at h1
    have h2 := mul_le_mul_of_nonneg_left w361782 w401770
    have h3 := dist_triangle u (r ⊞₂ ρ • s) (y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o))
    nlinarith

theorem w091555 [Nonempty Φ] {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) {y : w889322 w (Γ × Φ)} {R D o : ℝ} (hR : R ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) : v542217 (push y) (R + δ) (D + S₁ ^ 6 * Real.log S) (o + 2 * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := w264918 Φ hX.1
  have w651203 : w369767 (v908891 X U) := w250976.2 ⟨hX, hU, hind.symm⟩
  rw [w870069 y X U w651203]
  obtain ⟨r, hr', hd⟩ := h _ w651203
  obtain ⟨ω, hΛ⟩ := hr.w644784
  have hS := hr.w414919
  have hS₁ := hr.w890057
  have w648064 := hr.w163366
  have w462571 : S₁ ^ 5 ≤ S := le_trans (pow_le_pow_right₀ (by linarith [hr.w890057]) (by norm_num)) hr.w252365
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hr.w458423
  have hδ1 := hr.w922889
  have w749463 : 1 ≤ S₁ * δ := by
    have w578125 := hr.w458423
    rw [div_le_iff₀ (by linarith)] at w578125
    linarith
  set a : ℝ := 2 * S₁ / δ with ha
  have ha0 : 0 ≤ a := by positivity
  have w257096 : a * δ = 2 * S₁ := by rw [ha]; field_simp
  have haS : a ≤ 2 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ w522544]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have w595136 : 0 < N := Nat.succ_pos _
  have w984532 : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have w729679 : (N : ℝ) ≤ 4 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have h2 : a ^ 2 ≤ (2 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h4 : (2 : ℝ) ≤ S₁ ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ S₁ by linarith)]
  have h5 : 5 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 5 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have w790653 : (N : ℝ) ≤ S := by linarith
  have hinv : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le (by linarith) w648064) hr.w458423
  obtain ⟨u, hu, hud, -⟩ := w917266 w.w727006 ω hS hinv hδ1 (by linarith) (by linarith) hX.1 hr' w595136 w790653
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt w984532
  have w494859 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast w595136)
  have w424751 : 2 * R / Real.sqrt N ≤ δ := by
    rw [div_le_iff₀ w494859]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have w239942 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    have w751008 : (N : ℝ) * (R + 1) ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with h0 | h0
      · exact mul_le_mul w729679 (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by positivity
        linarith
    have w911673 : 4 * 10 ^ 5 * ((4 * S₁ ^ 4 + 2) * (S₁ + 1)) ≤ S₁ ^ 6 := by
      have e1 : (4 * S₁ ^ 4 + 2) * (S₁ + 1) ≤ 10 * S₁ ^ 5 := by nlinarith
      have e2 : 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ ^ 6 := by
        have := mul_le_mul_of_nonneg_right (show (4 * 10 ^ 6 : ℝ) ≤ S₁ by linarith)
          (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
        calc 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
          _ = S₁ ^ 6 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w751008 (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 5)) w239942
    have := mul_le_mul_of_nonneg_right w911673 w239942
    nlinarith
  · have h1 := v155653.w646289 X r (y.Y (v908891 X U))
    have h2 := dist_triangle u (w831599 X r) (w831599 X (y.Y (v908891 X U)))
    linarith

theorem w499848 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ)
    (w249129 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {y : w889322 w Γ} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (w145985 θ y) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * θ + 3) * δ) := by
  have hro : w182047.w111917 S S₁ δ := ⟨hr.w890057, hr.w252365,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.w890057]) (by linarith [hr.w890057])) hr.w458423, hr.w922889, hr.w644784⟩
  intro X hX
  have w522544 : 0 < δ := lt_of_lt_of_le (by have := hr.w890057; positivity) hr.w458423
  have hS : 0 ≤ S := by linarith [hr.w414919]
  have hη : 1 / (8 * S₁) ≤ δ / 2 := by
    have h := hr.w458423
    rw [div_le_iff₀ (by linarith [hr.w890057])] at h
    rw [div_le_div_iff₀ (by linarith [hr.w890057]) (by norm_num)]
    linarith
  have hA := w182047.w081097 hro hη (by linarith [hr.w922889]) hX (y.fix X hX) θ hθ hσ w249129 hH (h X hX)
    (by linarith [hr.w922889]) (by linarith)
  have w801081 : 0 ≤ (θ : ℝ) * δ := mul_nonneg (NNReal.coe_nonneg θ) w522544.le
  exact w178017.v090508.mono _ hA (by linarith [hr.w922889]) le_rfl (by linarith)

theorem w748921 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) {N : ℕ} (hN : 1 ≤ N) {y : w889322 w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : v542217 y R D o) :
    v542217 (w889322.v361912 fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  obtain ⟨ω, hΛ⟩ := hr.w644784
  exact w152014.w378970 hr.w414919 hr.w890057 hr.w163366 hr.w458423 hr.w922889 ω hΛ hN hR hD h

end One

section w200342

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem w662533 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {y : w889322 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (v243971 ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  have hro : w182047.w111917 S S₁ δ := ⟨hr.w890057, hr.w252365,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.w890057]) (by linarith [hr.w890057])) hr.w458423, hr.w922889, hr.w644784⟩
  exact w182047.w956805 hro hr.w458423 ρ hρ q' hσ w249129 hH hR hR' hD h

theorem w888137 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : w889322 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (w792382 θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  have hro : w182047.w111917 S S₁ δ := ⟨hr.w890057, hr.w252365,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.w890057]) (by linarith [hr.w890057])) hr.w458423, hr.w922889, hr.w644784⟩
  exact w182047.w199306 hro hr.w458423 θ hθ q' hσ w249129 hH hR hR' hD h

end w200342

end v477383

end w920300
