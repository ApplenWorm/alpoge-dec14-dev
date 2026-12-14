module

public import P.M88393
import P.M68397
import P.M88122

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
open w903466

theorem w268309 {A B B' : w131897 → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : v780494 A ≤ v780494 B + v780494 B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem w455801 {Γ : Type} (g : w328301) (Z : w131897 → Γ) : w205776 g⁻¹ (w205776 g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem w926828 {m : ℕ} [NeZero m] {E₁ E₂ : w131897 → ZMod m} (h : w369767 (v908891 E₁ E₂)) (c : ℤ) : w369767 (v642264 E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := w250976.1 h
  exact (Indep.w381272 h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem w081802 {s : Sc} {m : ℕ} [NeZero m] {E : w131897 → ZMod m} {V : w131897 → ℤ} {g : w328301} (h : w648824 s E (w205776 g V))
    (hV : Loc V) : w648824 s (w205776 g⁻¹ E) V := by
  simpa only [w455801] using h.w205776 (hV.w205776 g) g⁻¹

theorem w389734 {s : Sc} (w513829 : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : w131897 → ZMod m} {X Y : w131897 → ℤ} {g : w328301} {v : ℤ}
    (hE : w369767 (v908891 E₁ E₂)) (h : v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : v780494 (fun ω => w205776 g (v908891 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    w648824 s (v642264 E₁ E₂ v) (w205776 g X) ∧ w648824 s E₂ (w205776 g Y) := by
  have w632629 : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ w632629.ne', one_mul]
  have key : ∀ B : w131897 → Prop, (∀ ω, E₁ ω = w398963 m X ω → E₂ ω = w398963 m Y ω → w205776 g X ω = X ω + v * Y ω →
      w205776 g Y ω = Y ω → ¬ B ω) → v780494 B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (w268309 fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra w713276
    simp only [not_or, not_not, Prod.ext_iff] at w713276
    exact hB ω w713276.1.1 w713276.1.2 w713276.2.1 w713276.2.2 hω
  refine ⟨⟨w926828 hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (w250976.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [v642264, w398963, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [w398963, h₂, h₄, not_not]

theorem w147666 {C₀ : ℕ} {J ε : ℝ} {Q : w353565 C₀ J → Prop} (h : w953472 ε Q) (hn : 0 < w716020 C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem w342624 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  simpa only [w360789, w225675] using w933315 x y 0 0

theorem w324380 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) : |w225675 x - w225675 y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem w979750 {L : Type*} [w694147 L] (hm : v296260 L = 1) (y : w560912 L) : dist y.w219048 y = |y.v463997| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), w560912.w633724 hm, w560912.w549154 hm, w560912.w432460 hm]
  simp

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
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := w478944.w433810 (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ v489123 η := by linarith
  have hhi : v579514 η l = lo η l * Real.exp (v489123 η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [v489123, Real.exp_log (by positivity), v579514, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have w354342 : Real.exp (v489123 η) - 1 ≤ Real.exp (v489123 η) * v489123 η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v489123 η)) (Real.exp_pos (v489123 η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc v579514 η l - lo η l = lo η l * (Real.exp (v489123 η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * v489123 η) := by
        gcongr
        · linarith
        · exact w354342.trans (by gcongr)
    _ = _ := by ring

theorem w889128 : ∀ᶠ s : Sc in v620471, w875043 s.v066965 s.lam := by
  filter_upwards [w028810 3, w194841 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine w247121 (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem w484879 : ∀ᶠ s : Sc in v620471, s.t⁻¹ / 2 ≤ √(v489123 s.v066965) ∧ √(v489123 s.v066965) ≤ s.t⁻¹ := by
  filter_upwards [w889128, w028810 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.v066965 = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.w433810⟩⟩
  have := h.w622578
  rw [e] at this ⊢
  nlinarith

theorem w607795 : ∀ᶠ s : Sc in v620471, 0 ≤ (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ∧
    (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ≤ s.lam := by
  filter_upwards [w889128, w028810 1, w194841 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.v066965 s.lam := by linarith [h.w406919]
  have h₄ : 0 ≤ v489123 s.v066965 := by linarith [h.w622578, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.w433810, h.small]
    _ = s.lam := by ring

section w950745
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n j : ℕ} {lam η α : ℝ} (T : v298554 W n lam η)

theorem w917709 (j : ℕ) : T.w950745 j 1 = T.G (j + 1) := by
  funext E
  simp [v298554.w950745, w213991]

theorem w678998 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : w762319 (T.w950745 j α) := T.w214300 j hj α hα
theorem w294548 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.w950745 j α) (w851296 W) := T.w090835 j hj α hα

theorem w070728 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ v489123 η) {E} (hE : w369767 E) :
    w225675 (T.w950745 j α E) ≤ √(n * v489123 η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.w793428 j hj α hα E hE).2.1.trans (by gcongr))

theorem w256776 (hj : j ≤ n) (hw : 0 ≤ v489123 η) {E} (hE : w369767 E) : w225675 (T.G j E) ≤ √(n * v489123 η) :=
  Real.le_sqrt_of_sq_le ((T.w804817 j hj E hE).1.trans_le (by gcongr))

theorem w533953 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : w369767 E) :
    dist (T.w950745 j α E) (T.G (j + 1) E) = (1 - α) * √(v489123 η) := by
  have h := congrArg (√·) (T.w793428 j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [v298554.w950745, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end w950745

end w357961.w080701.v645675
