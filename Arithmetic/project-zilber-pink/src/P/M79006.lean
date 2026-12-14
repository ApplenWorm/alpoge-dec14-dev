module

public import P.M14040
public import P.M72875

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w899499 w986775 w067924 w956931 w070370 w626059)
export _root_.w357961.w080701 (w137064 w428642)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w181844
export _root_.w357961.w080701.w181844 (w612389 w918754 w810160 w240671 w268309 w956277)
export _root_.w357961.w080701.w181844 (w814336)
end w357961.w534253.w357961.w080701.w181844
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w181844
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w181844
open w903466

variable {K : Type} [Field K] {W : w058570 K} {Γ Δ Θ : Type}

theorem w478103 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using w933315 x y x y'
theorem w834225 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using w933315 x y x' y
theorem w342624 (x y : W.M.F) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  simpa [w225675] using w933315 x y 0 0
theorem w890222 (Z : w131897 → Γ) : v767560.w248633 {y : W.M.F | v050344 Z y} :=
  (w140289 Z).1.w014900 (w140289 Z).2
theorem w207485 (Z : w131897 → Γ) (u u' : W.M.F) : dist (w831599 Z u) (w831599 Z u') ≤ dist u u' := by
  simpa [w831599] using (v767560.w576907 (w890222 (W := W) Z)).dist_le_mul u u'
theorem w348128 (Z : w131897 → Γ) (u : W.M.F) : v050344 Z (w831599 Z u) := v767560.w441289 (w890222 Z) u
theorem w845051 {Z : w131897 → Γ} {u : W.M.F} (h : v050344 Z u) : w831599 Z u = u :=
  v767560.w999090 (w890222 Z) h
theorem w475878 (Z : w131897 → Γ) (u : W.M.F) : dist u (w831599 Z u) ≤ w225675 u :=
  v767560.w655158 (w890222 Z) u (w140289 Z).1.zero
theorem w188791 (u u' : W.M.F) : w225675 (w962033 u) ≤ w225675 (w962033 u') + dist u u' := by
  have w994276 : dist (w962033 u) (w962033 u') ≤ dist u u' := by
    simpa [w962033] using
      (v767560.w576907 ((w070370 (X := W.M.F)).1.w014900 w070370.2)).dist_le_mul u u'
  exact (dist_triangle _ (w962033 u') 0).trans ((add_comm _ _).trans_le (add_le_add le_rfl w994276))
theorem w005887 {Z : w131897 → Γ} {x y : W.M.F} (hx : v050344 Z x) (hy : v050344 Z y) : v050344 Z (x ⊞₂ y) :=
  (w140289 Z).1.box x hx y hy
theorem w979112 {Z : w131897 → Γ} {x : W.M.F} (hx : v050344 Z x) (c : ℝ≥0) : v050344 Z (c • x) :=
  (w140289 Z).1.smul c x hx
theorem w630077 [Fintype Γ] {x : (w131897 → Γ) → W.M.F} (h : Eqv x) {E : w131897 → Γ} (hE : w369767 E)
    {Z : w131897 → Δ} (w512847 : w704569 E Z) (c : ℝ≥0) : v050344 Z (c • x E) :=
  w979112 ((h.v062926 hE).mono w512847) c
theorem w315389 [Fintype Γ] {x : (w131897 → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem w877657 [Fintype Γ] [AddCommGroup Γ] {x : (w131897 → Γ) → W.M.F} (h : Le x (w851296 W)) :
    w838105 0 x fun E => (1 : ℝ≥0) • w851296 W E := fun E E' hE => by
  simp only [one_smul, h E E' hE, dist_self, le_refl]
theorem w195297 {A : w131897 → Γ} {B : w131897 → Δ} {E : w131897 → Θ} (h : Indep B A) (hE : w704569 E A)
    {u : W.M.F} (hu : v050344 (v908891 B E) u) : w831599 A u = w831599 E u := w067924 (w612389 h hE) hE hu

def w927159 (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem w263417 (s : Sc) : 0 ≤ w927159 s := Real.sqrt_nonneg _
theorem w431646 {s : Sc} (w513829 : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  (pow_le_of_le_one (inv_nonneg.2 (by linarith)) ((inv_anti₀ two_pos w513829).trans (by norm_num))
    (by norm_num)).trans ((inv_anti₀ two_pos w513829).trans_eq (one_div 2).symm)

private theorem w176774 {s : Sc} (w513829 : 2 ≤ s.J) {q L : ℝ} (h0 : 0 ≤ q) (hq : q ≤ s.J⁻¹ ^ 3)
    (w262360 : 0 ≤ L) (hL : L ≤ s.J) : √(Real.binEntropy q + q * L) ≤ w927159 s := by
  have h2 := w431646 w513829
  refine Real.sqrt_le_sqrt (add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩
    ⟨h0.trans hq, by linarith⟩ hq) ?_)
  exact (mul_le_mul_of_nonneg_right hq w262360).trans (mul_le_mul_of_nonneg_left hL (h0.trans hq))
theorem w667985 {s : Sc} (w513829 : 2 ≤ s.J) {Z Z' : w131897 → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : v780494 (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (w851296 W Z) (w851296 W Z') ≤ 2 * w927159 s := by
  have swap : H (v908891 Z Z') ≤ H (v908891 Z' Z) :=
    w899499 (h'.v908891 h) (w810160 (w240671 _ _) (w918754 _ _))
  have f := w956931 h h' hN
  have f' := w956931 h' h hN'
  rw [w956277] at f'
  have k := fun T (hT : T ≤ _) => (Real.sqrt_le_sqrt hT).trans (w176774 w513829 (w814336 _) hpr
    (Real.log_natCast_nonneg N) hl)
  linarith [w626059 (W := W) h h', k _ f, k (H (v908891 Z Z') - H Z) (by linarith)]
section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ]
  {s : Sc} (w513829 : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (w131897 → Γ) → W.M.F}
  (hx : Eqv x) {ϱ : ℝ≥0} (h : w838105 δ x fun E => ϱ • w851296 W E)
include w513829 hl hx h
theorem w305471 {E E' : w131897 → Γ} (hE : w369767 E) (w745764 : w369767 E')
    (hpr : v780494 (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * w927159 s := by
  refine (w670055 hx h hE w745764 hpr (w431646 w513829)).trans ?_
  gcongr
  exact w176774 w513829 (pow_nonneg (inv_nonneg.2 (by linarith)) 3) le_rfl
    (Real.log_natCast_nonneg _) hl
theorem w919661 {E f : w131897 → Γ} {V : w131897 → Δ} (hE : w369767 E) (hV : Loc V) (hf : w704569 f V) {τ : ℝ}
    (hpr : v780494 (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (w831599 V (x E)) ≤ 2 * δ + 4 * ϱ * w927159 s := by
  refine w080701.w200806 V (x E) fun g hg => ?_
  have loc : Loc fun ω => E ω ≠ f ω := (hE.1.v908891 (hV.w966344 hf)).w966344 (by w539688)
  have w043798 : v780494 (fun ω => w205776 g E ω ≠ f ω) ≤ τ := by
    rw [← show w205776 g f = f from funext fun ω => hf _ _ (congrFun hg ω)]
    exact (w428642 g loc).le.trans hpr
  rw [hx g E hE]
  exact w305471 w513829 hl hx h (hE.w205776 g) hE ((w268309 w043798 hpr fun ω h₁ h₂ h₃ =>
    h₃ ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans hτ)
end Res

variable [W.IsDense]
theorem w867783 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : w521195 a)
    (ha : v050344 Z a) (hy : v050344 Z' y) (hb : v050344 Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  have zero : w521195 (0 : W.M.F) := fun q _ => (w468558 q).le
  simpa using ((w986775 h zero hN (by simpa using hN) (w140289 Z).1.zero ha hy hb).2.2).symm
theorem w882685 {Γ' : Type} {Z₁ : w131897 → Γ'} {Z₂ : w131897 → Θ} (h : Indep Z₁ Z₂) {Z : w131897 → Γ}
    {E : w131897 → Δ} (w512847 : w704569 Z Z₁) (hE : w704569 E Z₂) {x y : W.M.F} (hx : v050344 Z₁ x) (hy : v050344 Z₂ y)
    (hN : w521195 x) (hN₀ : w521195 (w831599 Z x)) {D ν : ℝ} (hD : w225675 x ≤ D) (hν : w225675 (w962033 (w831599 E y)) ≤ ν) :
    dist (w831599 (v908891 Z E) (x ⊞₂ y)) (w831599 Z x ⊞₂ w831599 E y) ≤ √(2 * D * ν) := by
  have sq := w137064 h w512847 hE hx hy hN hN₀
  refine (le_abs_self _).trans (Real.abs_le_sqrt (sq.trans ?_))
  nlinarith [dist_nonneg (x := x) (y := w831599 Z x), w603083 (w962033 (w831599 E y)), w475878 Z x]
end w357961.w534253.w357961.w080701.w181844
