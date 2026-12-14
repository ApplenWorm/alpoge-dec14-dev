module

public import P.M87922
import P.M89851
import P.M88122

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w953472)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.v645675
open _root_.w357961 _root_.w357961.w080701
open w903466

theorem w268309 {A B B' : w131897 → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : v780494 A ≤ v780494 B + v780494 B' := by
  calc v780494 A ≤ v780494 fun ω => B ω ∨ B' ω := measureReal_mono fun ω hω => h ω hω
    _ ≤ v780494 B + v780494 B' := measureReal_union_le _ _

theorem w455801 {Γ : Type} (g : w328301) (Z : w131897 → Γ) : w205776 g⁻¹ (w205776 g Z) = Z := by
  funext ω; simp [w205776, Equiv.Perm.inv_def]

theorem w926828 {m : ℕ} [NeZero m] {E₁ E₂ : w131897 → ZMod m} (h : w369767 (v908891 E₁ E₂)) (c : ℤ) :
    w369767 (v642264 E₁ E₂ c) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m := ⟨fun x => (x.1 + c * x.2, x.2),
    fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  exact (w250976.1 (h.comp (w546029 e) : w369767 (v908891 (v642264 E₁ E₂ c) E₂))).1

theorem w081802 {s : Sc} {m : ℕ} [NeZero m] {E : w131897 → ZMod m} {V : w131897 → ℤ} {g : w328301}
    (h : w648824 s E (w205776 g V)) (hV : Loc V) : w648824 s (w205776 g⁻¹ E) V := by
  simpa [w455801] using h.w205776 (hV.w205776 g) g⁻¹

theorem w389734 {s : Sc} (w513829 : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : w131897 → ZMod m} {X Y : w131897 → ℤ}
    {g : w328301} {v : ℤ} (hE : w369767 (v908891 E₁ E₂))
    (h : v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : v780494 (fun ω => w205776 g (v908891 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    w648824 s (v642264 E₁ E₂ v) (w205776 g X) ∧ w648824 s E₂ (w205776 g Y) := by
  have h4 : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) w513829
  have key : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4]
  have w375114 : ∀ A : w131897 → Prop, (∀ ω, A ω → (E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ∨
      w205776 g (v908891 X Y) ω ≠ (X ω + v * Y ω, Y ω)) → v780494 A ≤ s.J⁻¹ ^ 4 := fun A hA =>
    (w268309 hA).trans (by linarith)
  refine ⟨⟨w926828 hE v, w375114 _ fun ω hω => ?_⟩, ⟨(w250976.1 hE).2.1, w375114 _ fun ω hω => ?_⟩⟩
  all_goals
    by_contra hc; push Not at hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    simp only [w205776, v908891, Function.comp, Prod.mk.injEq] at h3
    apply hω; simp only [v642264, w398963, w205776, Function.comp, h1, h2, h3.1, h3.2]
    all_goals push_cast; ring

theorem w147666 {C₀ : ℕ} {J ε : ℝ} {Q : w353565 C₀ J → Prop} (h : w953472 ε Q) (hn : 0 < w716020 C₀ J) :
    0 ≤ ε := by
  obtain ⟨w757149, hb, -⟩ := h
  have : (0 : ℝ) < w716020 C₀ J := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg w757149.card : (0 : ℝ) ≤ _)]

theorem w342624 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  simpa [w225675] using w933315 x y 0 0

theorem w324380 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) :
    |w225675 x - w225675 y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem w979750 {L : Type*} [w694147 L] (hm : v296260 L = 1) (y : w560912 L) :
    dist y.w219048 y = |y.v463997| := by
  have h := w560912.w633724 hm y.w219048 y
  rw [w560912.w549154 hm, dist_self, w560912.w432460 hm] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs]; ring_nf

structure w875043 (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  w622578 : η / 2 ≤ v489123 η
  w433810 : v489123 η ≤ η
  w419725 : Real.exp (v489123 η) ≤ 1 + η
  w406919 : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : v579514 η l - lo η l ≤ (1 + η) * lo η l * v489123 η

theorem w247121 {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : w875043 η l := by
  have hx : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have hw : v489123 η = Real.log ((1 + η / 2) / (1 - η / 4)) := rfl
  have up := Real.log_le_sub_one_of_pos hq
  have w807418 := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div, one_sub_div (by positivity), div_le_iff₀ (by linarith), ← hw] at w807418
  rw [div_sub_one hx.ne', le_div_iff₀ hx, ← hw] at up
  have hw0 : 0 ≤ v489123 η := by nlinarith
  refine ⟨h0, h4, by nlinarith, by nlinarith, ?_, by simp only [lo]; nlinarith,
    by simp only [lo]; nlinarith, ?_⟩
  · rw [hw, Real.exp_log hq, div_le_iff₀ hx]; nlinarith
  · simp only [v579514, lo]
    nlinarith [mul_le_mul_of_nonneg_left w807418 hl, mul_nonneg (mul_nonneg hl hw0) h0.le,
      mul_nonneg (mul_nonneg hl hw0) (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - η))]

theorem w889128 : ∀ᶠ s : Sc in v620471, w875043 s.v066965 s.lam := by
  filter_upwards [w028810 3, w194841 0] with s ht hl
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have hp : 0 < s.t⁻¹ := inv_pos.2 (by linarith)
  have he : s.v066965 = s.t⁻¹ ^ 2 := rfl
  exact w247121 (by rw [he]; positivity) (by rw [he]; nlinarith) hl

theorem w484879 : ∀ᶠ s : Sc in v620471, s.t⁻¹ / 2 ≤ √(v489123 s.v066965) ∧ √(v489123 s.v066965) ≤ s.t⁻¹ := by
  filter_upwards [w889128, w028810 3] with s w ht
  have w846707 : 0 ≤ s.t⁻¹ := inv_nonneg.2 (by linarith)
  have he : s.v066965 = s.t⁻¹ ^ 2 := rfl
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ s.t⁻¹ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [w.w622578])
  · rw [← Real.sqrt_sq w846707, ← he]; exact Real.sqrt_le_sqrt w.w433810

theorem w607795 : ∀ᶠ s : Sc in v620471, 0 ≤ (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ∧
    (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ≤ s.lam := by
  filter_upwards [w889128, w028810 3] with s w ht
  have hr : 3 / √s.t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have he : s.v066965 ≤ 1 / 9 := show s.t⁻¹ ^ 2 ≤ 1 / 9 by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
  have hl : 0 ≤ s.lam := by linarith [w.w406919, w.lo_le]
  have w308160 : 0 ≤ lo s.v066965 s.lam := by linarith [w.w406919]
  have hw0 : 0 ≤ v489123 s.v066965 := by linarith [w.w622578, w.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ≤ 4 * s.lam * s.v066965 := by
        gcongr <;> first | linarith | exact w.lo_le | exact w.w433810
    _ ≤ s.lam := by nlinarith [mul_le_mul_of_nonneg_left he hl]

section w950745
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n j : ℕ} {lam η α : ℝ}
  (T : v298554 W n lam η)

theorem w917709 (j : ℕ) : T.w950745 j 1 = T.G (j + 1) := by
  funext E; simp [v298554.w950745, w213991]

theorem w678998 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : w762319 (T.w950745 j α) :=
  T.w214300 j hj α hα

theorem w294548 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.w950745 j α) (w851296 W) :=
  T.w090835 j hj α hα

theorem w070728 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ v489123 η) {E} (hE : w369767 E) :
    w225675 (T.w950745 j α E) ≤ √(n * v489123 η) := by
  have hn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.w793428 j hj α hα E hE).2.1.trans (by nlinarith))

theorem w256776 (hj : j ≤ n) (hw : 0 ≤ v489123 η) {E} (hE : w369767 E) :
    w225675 (T.G j E) ≤ √(n * v489123 η) := by
  have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le (by nlinarith [(T.w804817 j hj E hE).1])

theorem w533953 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : w369767 E) :
    dist (T.w950745 j α E) (T.G (j + 1) E) = (1 - α) * √(v489123 η) := by
  rw [← Real.sqrt_sq dist_nonneg, v298554.w950745, (T.w793428 j hj α hα E hE).2.2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hα.2])]

end w950745

end w357961.w534253.w357961.w080701.v645675
