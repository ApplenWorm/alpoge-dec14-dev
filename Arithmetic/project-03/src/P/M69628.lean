module

public import P.M06566
import P.M30928

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace w342987
variable (S : w342987 dep) (t : w846893.v973332 dep → ℕ)
theorem w940497 (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.v129527 S.P ≤ Z') :
    S.w626286 t (Z ⊓ Z') = S.w626286 t Z ⊓ S.w626286 t Z' := by
  rw [w626286, S.m.lift_inf Z Z' (S.w265151.trans h), (w403251.w382674 S.v494687).u_inf, inf_inf_distrib_left]
  rfl
theorem w002451 : (Fintype.card (w529675 S.p dep S.P.N) : ℝ) =
    (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => w403251.w241452.symm))

private theorem v893965.v479103 {S : w342987 dep} {t : w846893.v973332 dep → ℕ} {C₀ : ℝ} (h : S.v893965 t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem w647621 {Z : S.Ω.Sub Unit} (h : S.X.v129527 S.P ≤ Z) :
    w553964 (Z ⊓ S.X.M S.P) - w553964 (S.X.v436134 S.P) ≤ w553964 (S.m.lift Z) ∧
      w553964 (S.m.lift Z) ≤ w553964 (Z ⊓ S.X.M S.P) - w553964 (S.X.v436134 S.P) + 2 * S.P.ε * S.X.w702372 S.P := by
  have lower := S.m.w649978 Z
  have upper := S.m.w459166 Z
  rw [inf_eq_right.2 (S.w265151.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) ≤ S.P.ε * (2 * S.X.w702372 S.P) :=
    mul_le_mul (by nlinarith [w403251.w315521 S]) S.w797967
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.w360961]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem w245887 : S.X.w702372 S.P = w553964 (S.X.M S.P) - w553964 (S.X.v129527 S.P) := by
  rw [w207321.w702372, w919496.rel, inf_eq_right.2 S.w298902]
  rfl
end w342987

theorem v333875 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ →
    |Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P| ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, hC, count⟩ := w403251.w027658 dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (w846893.v973332 dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.v479103
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.w391641
  have w919233 := w403251.w793685 S
  have hε := S.ok.ε_pos
  have hε₁ := w403251.w315521 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ w553964 (S.v382616 t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.w002451]
  set V := volume.real (w790592 (w846893.v973332 dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have w076856 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.w818240 * w553964 (S.v382616 t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.w818240 * w553964 (S.v382616 t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.w818240 * w553964 (S.v382616 t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (w846893.v973332 dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (w846893.v973332 dep)) * (S.P.ε * (2 * S.X.w702372 S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w919233 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have w926000 := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem w185135 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ →
    w553964 (⊤ : S.m.N.Sub Unit) - w553964 (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift (S.X.v129527 S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, hC, count⟩ := w403251.w760020 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (w846893.v973332 dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.v479103
  have image := w403251.w992944 S t ht.high
  have top := (S.w647621 (le_top (a := S.X.v129527 S.P))).2
  have w057773 := (S.w647621 le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.w298902] at w057773
  have l₂ := (abs_le.1 S.w391641).2
  have w919233 := w403251.w793685 S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have w062960 : 0 ≤ w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) := sub_nonneg.2 (w367611.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.w818240 * (w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (w790592 (w846893.v973332 dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low w062960
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (w846893.v973332 dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (w846893.v973332 dep)) * (S.P.ε * (2 * S.X.w702372 S.P)) := by gcongr
  linarith [S.w245887]

theorem w843673 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ → ∀ Z, S.X.v129527 S.P ≤ Z → Z ≤ S.X.M S.P →
    |w553964 (S.w626286 t Z) - (w553964 Z - w553964 (S.X.v129527 S.P))| ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := v333875 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, w708589⟩ := w185135 dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have w938749 := w708589 S (hS.trans (min_le_right ..)) t ht
  have w800454 := w403251.w268034 S.v494687 ((S.v382616 t).pow _) (S.m.lift Z)
  have below := w367611.monotone (sup_le_sup_left (S.m.mono hO) (((S.v382616 t).pow _).w499642 S.v494687))
  have above := w367611.monotone (le_top (a := ((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift Z))
  obtain ⟨u₁, w188269⟩ := S.w647621 (le_top (a := S.X.v129527 S.P))
  obtain ⟨z₁, z₂⟩ := S.w647621 hO
  rw [S.m.lift_top, top_inf_eq] at u₁ w188269
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [w814998] at w800454
  have pos : 0 ≤ C₂ * S.P.ε * S.X.w702372 S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.w309776.le
  rw [w342987.w626286, abs_le]
  constructor <;> linarith [S.w245887]

end w357961.w560388.w779380
