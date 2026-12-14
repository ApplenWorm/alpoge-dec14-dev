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
  unfold w626286
  rw [S.m.lift_inf Z Z' (S.w265151.trans h),
    (w403251.w382674 S.v494687).u_inf, inf_inf_distrib_left]
theorem w002451 : (Fintype.card (w529675 S.p dep S.P.N) : ℝ) =
    (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card,
    Nat.card_congr (α := w529675 S.p dep S.P.N)
      (Equiv.subtypeEquivRight fun _ => w403251.w241452.symm)]

private theorem v893965.v479103 {S : w342987 dep} {t : w846893.v973332 dep → ℕ} {C₀ : ℝ}
    (h : S.v893965 t C₀) : 0 ≤ C₀ := by
  nlinarith [(abs_nonneg _).trans h.mass, mul_pos S.ok.ε_pos S.ok.r_pos]

private theorem w647621 {Z : S.Ω.Sub Unit} (h : S.X.v129527 S.P ≤ Z) :
    w553964 (Z ⊓ S.X.M S.P) - w553964 (S.X.v436134 S.P) ≤ w553964 (S.m.lift Z) ∧
      w553964 (S.m.lift Z) ≤ w553964 (Z ⊓ S.X.M S.P) - w553964 (S.X.v436134 S.P) + 2 * S.P.ε * S.X.w702372 S.P := by
  have hK := inf_eq_right.2 (S.w265151.trans h)
  have hε := S.ok.ε_pos.le
  have hr := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.w360961] : (0 : ℝ) ≤ S.P.Δ)
    (Fintype.card (w846893.v973332 dep)))
  refine ⟨hK ▸ S.m.w649978 Z, (hK ▸ S.m.w459166 Z).trans ?_⟩
  nlinarith [mul_le_mul (by nlinarith [w403251.w315521 S] : S.P.ε ^ 2 ≤ S.P.ε)
    S.w797967 hr hε]

private theorem w245887 : S.X.w702372 S.P = w553964 (S.X.M S.P) - w553964 (S.X.v129527 S.P) := by
  rw [w207321.w702372, w919496.rel, inf_eq_right.2 S.w298902]; rfl
end w342987

theorem v333875 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ →
    |Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P| ≤
      C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, hC, count⟩ := w403251.w027658 dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (w846893.v973332 dep)), 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [S.w002451, abs_of_nonneg ht.v479103]
  set V := volume.real (w790592 (w846893.v973332 dep) S.P.N)
  set b := (Fintype.card (w846893.v973332 dep) : ℝ)
  set g := w553964 (S.v382616 t)
  have hg : 0 ≤ g := w629957 (M := S.m.N) (ι := Unit) ▸ w367611.monotone bot_le
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨n₁, n₂⟩ := count S
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.w391641
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have h1 := w403251.w315521 S
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have hC₀ := ht.v479103
  have e := mul_le_mul_of_nonneg_left (w403251.w793685 S) hε.le
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_right n₁ hg, mul_le_mul_of_nonneg_left m₁ hV,
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b),
      (by positivity : 0 ≤ (C + C * C₀) * (S.P.ε * (S.P.r * V)))]
  · nlinarith [mul_le_mul_of_nonneg_right n₂ hg,
      mul_le_mul_of_nonneg_left m₂ (by positivity : 0 ≤ (1 + C * S.P.ε) * V),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * (C₀ * S.P.ε * S.P.r * V)),
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b)]

private theorem w185135 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ →
    w553964 (⊤ : S.m.N.Sub Unit) - w553964 (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift (S.X.v129527 S.P) :
      S.m.N.Sub Unit) ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, hC, count⟩ := w403251.w760020 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (w846893.v973332 dep)) + 2, 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [abs_of_nonneg ht.v479103]
  obtain ⟨V', c₁, c₂, c₃, c₄⟩ := count S
  set V := volume.real (w790592 (w846893.v973332 dep) S.P.N)
  set b := (Fintype.card (w846893.v973332 dep) : ℝ)
  have hk : w553964 (S.v382616 t ⊓ S.v569334) ≤ w553964 (S.v382616 t) := w367611.monotone inf_le_left
  have w373349 := w403251.w992944 S t ht.high
  have top := (S.w647621 (le_top : S.X.v129527 S.P ≤ ⊤)).2
  have low := (S.w647621 le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.w298902] at low
  obtain ⟨m₁, -⟩ := abs_le.1 ht.mass
  obtain ⟨-, l₂⟩ := abs_le.1 S.w391641
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have hC₀ := ht.v479103
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have e := mul_le_mul_of_nonneg_left (w403251.w793685 S) hε.le
  nlinarith [S.w245887, ht.ker, mul_le_mul_of_nonneg_right c₁ (sub_nonneg.2 hk),
    mul_le_mul_of_nonneg_left c₄ S.ok.r_pos.le,
    mul_le_mul_of_nonneg_left c₃ (by positivity : 0 ≤ C₀ * S.P.ε * S.P.r),
    mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + 2 * C₀ + 10 * b),
    mul_le_mul_of_nonneg_left (show S.P.r - 2 * (C₀ * S.P.ε * S.P.r) ≤
      S.w818240 * (w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334)) by linarith [ht.ker]) c₂]

theorem w843673 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ → ∀ Z,
    S.X.v129527 S.P ≤ Z → Z ≤ S.X.M S.P →
    |w553964 (S.w626286 t Z) - (w553964 Z - w553964 (S.X.v129527 S.P))| ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := v333875 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, w708589⟩ := w185135 dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hε t ht Z hO hM => ?_⟩
  have w800454 := w403251.w268034 S.v494687 ((S.v382616 t).pow _) (S.m.lift Z)
  rw [w814998] at w800454
  have mono : w553964 (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift (S.X.v129527 S.P) : S.m.N.Sub Unit) ≤
      w553964 (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift Z : S.m.N.Sub Unit) :=
    w367611.monotone (sup_le_sup_left (S.m.mono hO) _)
  have up := w367611.monotone
    (le_top : (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift Z : S.m.N.Sub Unit) ≤ ⊤)
  have top := S.w647621 (le_top : S.X.v129527 S.P ≤ ⊤)
  have z := S.w647621 hO
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 hM] at z
  have t₁ := abs_le.1 (tot S (hε.trans (min_le_left _ _)) t ht)
  have c := w708589 S (hε.trans (min_le_right _ _)) t ht
  have := S.ok.ε_pos; have := S.w309776
  rw [abs_le, w342987.w626286]; constructor <;> nlinarith [S.w245887, top.1, top.2, z.1, z.2]

end w357961.w560388.w779380
