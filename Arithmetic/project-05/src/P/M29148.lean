module
public import P.M91534
public import P.M50171
public import P.M61890
public import P.M13212

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
variable [w439130.w181769.v080436]
open w903466
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : w439130.w181769.v037641 s n C₀ p)
  {T : v298554 W n s.lam (w439130.w181769.v066965 s)} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
theorem _root_.w439130.w181769.w019804 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w225675 (s.w900349 • w851296 W E) ≤ s.lam * (w439130.w181769.v594492 s) := by
  rw [w889675, h.w005002]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.w115822])).2 h.w885716.le
  rw [w761826 hE.1, hE.H, ZMod.card]
  exact h.w278835
include hj
omit [W.IsDense] in
theorem _root_.w439130.w181769.w256776 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w225675 (w999028 (w439130.w181769.v066965 s) s.lam • T.G j E) ≤ 2 * s.lam * (w439130.w181769.v594492 s) := by
  rw [w889675]
  refine mul_le_mul h.w892923.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.w115822])).2 (w603083 _)
    (by linarith [h.w885716])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.w804817 j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.w433810, h.w804391, h.w115822]
omit [W.IsDense] in
theorem _root_.w439130.w181769.w473015 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w225675 (T.q j E) ≤ 2 * s.lam * (w439130.w181769.v594492 s) := by
  refine (T.w215372 j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.w885716]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.w115822], by nlinarith [h.w804391, h.w115822]⟩
theorem _root_.w439130.w181769.w718782 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (w158248 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * (w439130.w181769.v594492 s)) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (w131897 → ZMod q) → W.M.F} {X : w131897 → ZMod q} {X' : w131897 → ZMod q'}
    (hS : w681938 T j δ yo) (hP : w286200 T j δ (2 * q') yo) (hu : w369767 (v908891 X X')) {E₀ : w131897 → ZMod (p ^ n)}
    (w472889 : w369767 E₀) (w277399 : v780494 (fun ω => E₀ ω ≠ w398963 _ (w136914 X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (w573381 : w225675 (w962033 (w831599 X' (ρ • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X'))))) ≤ δ) :
    ∃ yh, w698470 T j (5 * ε) yh ∧
      ∀ E, w648824 s E (w136914 X') → dist (w831599 X' (ρ • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨w275999, -, iX⟩ := w250976.1 hu
  obtain ⟨w407511, w886459⟩ := h.v467792 4
  obtain ⟨w130887, w624511⟩ := h.v467792 3
  have w694965 : (1 : ℝ) ≤ ρ := hρ
  have w013169 : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) w694965
  have w653026 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have w190203 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * (w439130.w181769.v594492 s) := mul_nonneg h.w885716.le (by linarith [h.w115822])
  have hlt' : s.lam * (w439130.w181769.v594492 s) ≤ ρ * (s.lam * (w439130.w181769.v594492 s)) := le_mul_of_one_le_left hlt w694965
  have eqv : Eqv (w654339 s.w900349 ρ yo : (w131897 → ZMod (p ^ n)) → W.M.F) := w624666 s.w900349 ρ hS.eqv
  have up := w058920 hj hS.eqv hP (by linarith) s.w900349 ρ
  obtain ⟨E₁, w928012, w070530, w351294⟩ := w477446 (V := w398963 (p ^ n) (w136914 X')) iX.symm (by w539688) w472889
  replace w351294 := w351294.trans w277399
  have d₁ := w439130.w181769.w622592 hj h hS (ρ := ρ) hq hP (by linarith [h.w998777]) (by linarith) w275999 w928012 w070530.symm
    (w351294.trans (by linarith))
  have hν : ∀ E : w131897 → ZMod (p ^ n), w369767 E → w225675 (w962033 (w654339 s.w900349 ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [w898336 eqv hE w928012]
    refine (w188791 _ _).trans ((add_le_add w573381 ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := w439130.w181769.w778792 hj h hS w158248 hρ (D := 3 * ρ * s.lam * (w439130.w181769.v594492 s)) (fun E E' hE w745764 => by
    refine (w342624 _ _).trans ?_
    rw [w889675]
    linarith [w439130.w181769.w019804 (W := W) h w745764, mul_le_mul_of_nonneg_left (w439130.w181769.w473015 (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * w999028 (w439130.w181769.v066965 s) s.lam)
    (h.w892923.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) w694965)) up
    (fun E E' hE => by simpa only [mul_smul] using w728403 hj hS.eqv hP (by linarith) s.w900349 ρ hE)
    (D := 3 * ρ * s.lam * (w439130.w181769.v594492 s)) (fun E E' hE w745764 => by
      refine (w342624 _ _).trans ?_
      rw [mul_smul, w889675 ρ]
      linarith [show w225675 (s.lam.toNNReal • w851296 W E) ≤ _ from w439130.w181769.w019804 h hE,
        mul_le_mul_of_nonneg_left (w439130.w181769.w256776 (T := T) h hj w745764) ρ.coe_nonneg]) hν
  refine ⟨w654339 s.w900349 ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := w305471 h.w179413 h.w746282 eqv up w928012 hE.1
    ((w268309 w351294 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.w241360 (ϱ := s.w900349) (by rw [h.w005002]; linarith [h.w885716])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end w357961.w080701.w181844
