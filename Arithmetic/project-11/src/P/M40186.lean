import P.M60317
import P.M46515
import P.M70656
import P.M72146
import P.M49428
import P.M26108

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

private theorem w540759 {σ : Type} [DecidableEq σ] (Z : σ → w226370) (α γ : σ) :
    w626543 Z α γ 1 0 = Z := by
  simp [w626543]

private theorem w962822 {σ : Type} [Finite σ] [DecidableEq σ] {Z Z' : σ → w226370} {p : ℝ}
    (w512847 : w587580 Z Z' p) (α γ : σ) (b c : ℤ) : w587580 (w626543 Z α γ b c) (w626543 Z' α
             γ b c) p := by
  have := Fintype.ofFinite σ
  convert w472476 Z Z' p w512847 (fun x v => if x = α then b * v α + c * v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx : x = α <;> simp [w626543, hx]

private theorem w774405 {σ : Type} (g : w354531) (Z : σ → w226370) : w982874 g⁻¹ (w982874 g
    Z) = Z :=
  funext fun α => w080701.w046331.w455801 g (Z α)

private theorem w819358 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ β₀ : w036615 dep, G.w036615.v153197 β₀ = l ∧ G.w036615.v879376 β₀ = 0 ∧ ∀ β : w036615 dep, G.w036615.v153197 β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj0 : j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl

private theorem w783825 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : w536022 dep → w226370)
    (z : ι → ℤ) (l : ι) (β₀ : w036615 dep) (hl : G.w036615.v153197 β₀ = l)
    (huniq : ∀ β : w036615 dep, G.w036615.v153197 β = l → β = β₀) :
    w626543 (G.v099498 dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.v099498 dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [w626543, G.v099498]
  | false =>
    by_cases hβ : β = β₀
    · subst hβ
      simp [w626543, G.v099498, hl]
    · have w061750 : G.w036615.v153197 β ≠ l := fun h => hβ (huniq β h)
      simp [w626543, G.v099498, hβ, w061750]

namespace v235887.v295377
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}
  (V : a.v295377)

theorem w791010 (h : K.w141924) (hs : w554842 K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : w036615 dep → ℝ≥0) (hz : a.v732368 z) (hl : dep l = 1) (w147078 : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (w298011 : g ≤ K.Q)
    (w721173 : ∀ β, s β = if G.w036615.v153197 β = l then 1 else 0) :
    w683092.w996999 A u (g * K.w338779) (V.w130487 ⟨z, s, 0, b⟩) (V.w130487 ⟨0, s, 0, b
        - g⟩) ≤
      3 * K.w717789 2 * K.J := by
  have hN := h.w322204
  obtain ⟨β₀, w509319, w116099, w885853⟩ := w819358 hl
  have w168988 : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [w721173, w509319]
    · have w061750 : G.w036615.v153197 β ≠ l := fun h' => hβ (w885853 β h')
      simp [w721173, hβ, w061750]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : w036615 dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [w168988]; split_ifs <;> simp, by simp⟩
  have hw : w092124 s 0 := ⟨hst, β₀, Or.inl (by simp [w168988])⟩
  obtain ⟨w181829, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have w425870 : w004246 (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert w031312 hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, w646265, w116099, w168988]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (w255425 hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.w360916 (by norm_num)
    nlinarith [hN.w768790]
  have w651147 := w661388 a.frame a.w683768 0 a.w024166 (a.move z)
  have w459568 : K.w325583 (w982874 (a.move z) a.frame) a.w683768 (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { w024166 := w651147
      w641148 := fun δ => (a.size δ).2
      card := (w525460 hN hs).2.2
      ne := by simp
      w938749 := a.w938749 β₀
      w456294 := w181829.smul hN _ (V.w338160 s 0)
      rep := hrep.smul hN _ a.w024166.1
      w903596 := w425870
      sum_le := hsum }
  obtain ⟨f, w423081, hcon⟩ := h.w824416 _ _ _ _ _ _ w459568
  have w436055 : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.w734448 l = Real.exp (a.w734448 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.w592179 l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.w705503.le (hN.w429866 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.w734448 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.w734448 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg w147078.le⟩
  have w657051 : 0 < s₀ := by omega
  have w326349 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have w024330 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have w225177 : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd w657051 w326349
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos w326349 w657051)]
    linarith
  have w306636 : 0 < K.k := by have := hN.nodes.1; omega
  have w942730 : (0 : ℝ) < K.k := by exact_mod_cast w306636
  obtain ⟨hC₁, hC₂, w163632, -⟩ := hN.w096356
  have hφ : 0 ≤ g * K.w338779 := mul_nonneg hg hN.w604020.le
  have w857813 : 1 ≤ K.w717789 4 := hN.w823120 (by norm_num)
  have w251242 : (K.k : ℝ) * (2 * K.w717789 60) ≤ K.k * K.w717789 52 := by
    have := hN.w057182 (i := 52) (j := 60) (by norm_num)
    have := hN.w978070 60
    gcongr
    linarith
  have w634409 : (K.k : ℝ) * (2 * K.w717789 60) ≤ K.k * K.w717789 50 :=
    w251242.trans (by gcongr; exact hN.w216088 (by norm_num))
  have w586426 : 2 ≤ K.Q ^ 10 := by
    have := hN.w811410 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have w987972 : 100 ≤ K.Q ^ 9 := by
    have := hN.w811410 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, w916902⟩ := hcon s₀ u ⌈g * K.w338779⌉₊ (K.k * ⌈K.w717789 4⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.w717789 4⌉₊ : ℕ)) w657051 w326349 (Nat.mul_pos w306636 w163632)
  have w865293 : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.w717789 4⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.w717789 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have w783691 : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have w568169 : (V.level s 0 b : ℝ) - ⌈K.w717789 4⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ w942730]
    linarith
  have w764590 : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ w942730]
    linarith
  have hw₁ := V.w281947 s 0 b
  have hw₂ := V.w281947 s 0 (b - g)
  have hG₁ : g * K.w338779 ≤ ⌈g * K.w338779⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.w338779⌉₊ : ℝ) < g * K.w338779 + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 2 * K.w717789 4 := by
    rw [abs_le]
    constructor <;> linarith
  have w302935 : ((c - ⌈g * K.w338779⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.w338779⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.w338779⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      5 * K.w717789 4 := by
    rw [w302935, sub_div, mul_div_cancel_right₀ _ w942730.ne', abs_le]
    constructor <;> linarith
  have hf₀ := w423081 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, w540759] at hf₀
  have w253253 : K.w876224 (G.v099498 dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * K.w717789 52) 90 2 :=
    (hf₀.w606910 (i := 97) hN (a.w299417 z hz)).mono hN w251242 (by norm_num) le_rfl
  have w266882 := hf₀.smul hN (a.move z)⁻¹ w651147.1
  rw [w774405] at w266882
  have hHL := a.w741171 hN hs K.k s 0 _ w306636 hst (w266882.mono hN w634409 (by norm_num) w586426)
  rw [w444176.w480140 _ hf₀.1.1] at hHL
  rw [w444176.w480140 _ (V.w338160 s 0)] at w916902
  have w596599 := (w423081 s₀ w024330).w606910 (i := 97) hN (w962822 (a.w299417 z hz) _ _ 1 _)
  rw [hs₀, w783825 a.frame z l β₀ w509319 w885853] at w596599
  have w500537 : ∀ β, s β ≤ (0 : w036615 dep → ℝ≥0) β ∨ Function.update z l 0 (G.w036615.v153197 β) = 0 := by
    intro β
    by_cases hβ : G.w036615.v153197 β = l
    · right
      simp [hβ]
    · left
      simp [w721173, hβ]
  have w267843 : K.w876224 (G.v099498 dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * K.w717789 52) 90 2 := by
    rw [w444176.w067947 a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [w444176.w067947 a.frame (Function.update z l 0) s 0 _ _ _ _ _ w500537] at w596599
    exact w596599.mono hN w251242 (by norm_num) le_rfl
  have ts₁ := a.w813096 hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2 * K.w717789 4) w306636 hw
    w253253 hd₁
  have ts₂ := a.w813096 hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.w338779⌉₊ * K.k)
    (V.level s 0 (b - g)) (5 * K.w717789 4) w306636 hw w267843 hd₂
  rw [w302935] at ts₂
  have w824459 : a.v732368 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have w674005 := (w379186 hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have w389710 := (w379186 hN hs V ⟨0, s, 0, b - g⟩ ⟨w824459, hw⟩).1
  have dA := w674005.w624164 hN hs ts₁ (by omega)
  have w187344 := ts₂.w624164 hN hs w389710 (by omega)
  have hmid : w683092.w996999 A u ⌈g * K.w338779⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) ≤ 5 * K.w717789 5 * K.J := by
    have hX := (w683092.w574378 A u (⌈g * K.w338779⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have w578897 : (1 : ℝ) ≤ K.k * K.w717789 9 * K.w014017 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast w306636)
        (hN.w823120 (by norm_num))) hN.w416030
    have w513829 := le_mul_of_one_le_left hN.w705503.le w578897
    have w264636 : (K.k : ℝ) * (K.w717789 60 * K.w014017 * K.J) ≤
        K.k * (K.w717789 9 * K.w014017 * K.J) := by
      have := hN.w216088 (i := 9) (j := 60) (by norm_num)
      have := hN.w355061
      have := hN.w705503
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ w942730.le) hX
    have hB := mul_le_mul_of_nonneg_left hD w942730.le
    have e : (K.k : ℝ) * K.w717789 4 * (5 * K.w717789 5 * K.J) =
        5 * (K.k * K.w717789 9 * K.w014017 * K.J) := by
      linear_combination (5 * K.k * K.J) * K.w545562 4 5
    push_cast at w916902
    refine le_of_mul_le_mul_left ?_ (mul_pos w942730 (hN.w978070 4))
    linarith
  have hmono := (w620020.w738696 A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ : K.w338779 ≤ K.w014017 := by
    linarith [hN.w797536.2, hN.w355061]
  have w985744 : g * K.w338779 ≤ K.Q * K.w014017 :=
    mul_le_mul w298011 hσ hN.w604020.le hN.w955518.le
  have w223115 := hN.w402796 zero_le_one (i := 4) (j := 32) (by norm_num)
  have w038015 := hN.w402796 zero_le_one (i := 4) (j := 60) (by norm_num)
  have w308160 := hN.w355061.ne'
  have hq4 := (hN.w108856 4).ne'
  have hr₁ : 2 * (2 * K.w717789 4) / K.w014017 = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [w444176.w057680]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.w717789 4) / K.w014017 = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [w444176.w057680]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at w187344
  have w899510 := w919496.w858848 ((f 0).step c) (V.w130487 ⟨z, s, 0, b⟩)
  have w561995 := w919496.w858848 (V.w130487 ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
  rw [w919496.w189959] at dA w187344
  have hrel : w919496.rel (V.w130487 ⟨z, s, 0, b⟩) ((f 0).step c) +
      w919496.rel ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
        (V.w130487 ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.w108856 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have w234761 : Real.log u * (g * K.w338779) * (w919496.rel (V.w130487 ⟨z, s, 0, b⟩)
      ((f 0).step c) + w919496.rel ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
        (V.w130487 ⟨0, s, 0, b - g⟩)) ≤ 90 * K.w717789 3 * K.J := by
    have w513829 := hN.w705503
    have h₁ : Real.log u * (g * K.w338779) ≤ 3 * K.J * (K.Q * K.w014017) :=
      mul_le_mul w225177 w985744 hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (w919496.w858848 _ _) (w919496.w858848 _ _))
      (by have := hN.w955518; have := hN.w355061; positivity)
    have e : 3 * K.J * (K.Q * K.w014017) * (30 * (1 / (K.Q : ℝ) ^ 4)) =
        90 * K.w717789 3 * K.J := by
      have := hN.w955518.ne'
      rw [w444176.w057680]
      field_simp
      ring
    linarith
  have hfin : 90 * K.w717789 3 * K.J + 5 * K.w717789 5 * K.J ≤ 3 * K.w717789 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.w057182 (i := 2) (j := 3) (by norm_num)) hN.w705503.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.w057182 (i := 2) (j := 5) (by norm_num)) hN.w705503.le
    have h₃ := mul_pos (hN.w978070 2) hN.w705503
    linarith
  have t₁ := w683092.w210938 A u _ (V.w130487 ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.w130487 ⟨0, s, 0, b - g⟩) hφ
  have t₂ := w683092.w210938 A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) (V.w130487 ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (w683092.w574378 A u _ (V.w130487 ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (w683092.w574378 A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ *
      K.k))
    (V.w130487 ⟨0, s, 0, b - g⟩) hφ).2
  linarith

end v235887.v295377

end w403962.w816080
