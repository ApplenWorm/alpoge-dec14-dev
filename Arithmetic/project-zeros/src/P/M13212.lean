module

public import P.M91534

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
open w903466

theorem w898336 {K : Type} [Field K] {W : w058570 K} {Γ : Type} [Fintype Γ]
    {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {E E' : w131897 → Γ} (hE : w369767 E) (w745764 : w369767 E') :
    w962033 (x E) = w962033 (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 w745764.1 (w664926 hE w745764)
  subst hg
  rw [← hx g E hE]
  exact ((w406459 g (x E)).1).symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : v037641 s n C₀ p) {T : v298554 W n s.lam s.v066965} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem w019804 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w225675 (s.w900349 • w851296 W E) ≤ s.lam * s.t := by
  have sq := w761826 (W := W) hE.1
  rw [hE.H, ZMod.card] at sq
  rw [w889675, h.w005002]
  nlinarith [w603083 (w851296 W E), h.w115822, h.w278835, h.w885716]

include hj
omit [W.IsDense] in
theorem w256776 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w225675 (w999028 s.v066965 s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have : w225675 (T.G j E) ≤ s.t := by
    nlinarith [(T.w804817 j hj.le E hE).1, w603083 (T.G j E), h.w804391, h.w115822,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.w433810]
  rw [w889675]
  exact mul_le_mul h.w892923.2 this (w603083 _) (by linarith [h.w885716])

omit [W.IsDense] in
theorem w473015 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w225675 (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.w215372 j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.w885716]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.w115822], by nlinarith [h.w804391, h.w115822]⟩

theorem v395425 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (w158248 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε)
    (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε) (e₃ : √(s.lam ^ 2 / ρ) ≤ ε)
    {yo : (w131897 → ZMod q) → W.M.F} {X : w131897 → ZMod q} {X' : w131897 → ZMod q'} (hS : w681938 T j δ yo)
    (hP : w286200 T j δ (2 * q') yo) (hu : w369767 (v908891 X X')) {E₀ : w131897 → ZMod (p ^ n)}
    (w472889 : w369767 E₀) (w277399 : v780494 (fun ω => E₀ ω ≠ w398963 _ (w136914 X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (w573381 : w225675 (w962033 (w831599 X' (ρ • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X'))))) ≤ δ) :
    ∃ yh, w698470 T j (5 * ε) yh ∧
      ∀ E, w648824 s E (w136914 X') →
        dist (w831599 X' (ρ • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨w275999, -, iX⟩ := w250976.1 hu
  have r1 : (1 : ℝ) ≤ ρ := hρ
  have w389067 : δ ≤ ρ * δ := by nlinarith
  have rr : (ρ : ℝ) ≤ ρ * δ := by nlinarith
  have lt : 0 ≤ s.lam * s.t := mul_nonneg h.w885716.le (by linarith [h.w115822])
  have w967642 : s.lam * s.t ≤ ρ * (s.lam * s.t) := by nlinarith
  have w507425 := h.v467792 4
  have w710860 := h.v467792 3
  set y := w831599 X' (ρ • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X')))
  set yh := (w654339 s.w900349 ρ yo : (w131897 → ZMod (p ^ n)) → W.M.F)
  have eqv : Eqv yh := w624666 s.w900349 ρ hS.eqv
  have up := w058920 hj hS.eqv hP (by linarith) s.w900349 ρ
  obtain ⟨A, w871664, iA, n746359⟩ := w477446 (V := w398963 (p ^ n) (w136914 X')) iX.symm (by w539688) w472889
  have w022538 := n746359.trans w277399
  have w575121 : dist y (yh A) ≤ ρ * (3 * δ + 1) :=
    w622592 hj h hS hq hP (by linarith [h.w998777]) (by linarith) w275999 w871664 iA.symm
      (w022538.trans (by linarith))
  have hν : ∀ E, w369767 E → w225675 (w962033 (yh E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [w898336 eqv hE w871664]
    have := (w188791 _ _).trans (add_le_add w573381 ((dist_comm _ _).trans_le w575121))
    linarith
  have lo := low hj h hS w158248 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE w745764 => by
    have := mul_le_mul_of_nonneg_left (w473015 (T := T) h hj hE) ρ.coe_nonneg
    have := w019804 (W := W) h w745764
    refine (w342624 _ _).trans ?_
    rw [w889675]; linarith) hν
  have hc : s.lam ≤ ((ρ * w999028 s.v066965 s.lam : ℝ≥0) : ℝ) := by
    push_cast; nlinarith [h.w892923.1, h.w885716]
  have hi := high hj (T := T) eqv hc up
    (fun E E' hE => by simpa only [mul_smul] using w728403 hj hS.eqv hP (by linarith) s.w900349 ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE w745764 => by
      have := mul_le_mul_of_nonneg_left (w256776 (T := T) h hj w745764) ρ.coe_nonneg
      have : w225675 (s.lam.toNNReal • w851296 W E) ≤ s.lam * s.t := w019804 h hE
      refine (w342624 _ _).trans ?_
      rw [mul_smul, w889675 ρ]; linarith) hν
  refine ⟨yh, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (lo E E' hE).trans (by linarith),
    fun E E' hE => (hi E E' hE).trans (by linarith)⟩, fun E hE => ?_⟩
  have w118672 : v780494 (fun ω => A ω ≠ E ω) ≤ _ := w268309 w022538 hE.2 fun ω h₁ h₂ =>
    not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
  have w380272 := w305471 h.w179413 h.w746282 eqv up w871664 hE.1 (w118672.trans (by linarith))
  have := h.w241360 (ϱ := s.w900349) (by rw [h.w005002]; linarith [h.w885716])
  linarith [dist_triangle y (yh A) (yh E)]

end w357961.w080701.w181844
