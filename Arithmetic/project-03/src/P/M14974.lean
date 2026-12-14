module

public import P.M26407
public import P.M72875

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w181844

variable {Γ Δ Θ Λ : Type}
theorem w200806 {K : Type} [Field K] {W : w058570 K} (Z : w131897 → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : w328301, w205776 g Z = Z → dist (g • x) x ≤ δ) :
    dist x (w831599 Z x) ≤ δ := by
  have : IsIsometricSMul (w006465 (Setoid.ker Z)) W.M.F := ⟨fun g => isometry_smul W.M.F g.1⟩
  obtain ⟨y, hy, hd⟩ := w928693 (G := w006465 (Setoid.ker Z)) x δ fun g => h g.1 (w361524.2 g.2)
  have fix : v050344 Z y := fun g hg => hy ⟨g, w361524.1 hg⟩
  exact (w655158 ((w140289 Z).1.w014900 (w140289 Z).2) x fix).trans (dist_comm x y ▸ hd)

namespace w849039
theorem w999899 {g : w328301} {Z : w131897 → Γ} {V : w131897 → Δ} (h : w205776 g Z = Z) (hV : w704569 V Z) : w205776 g V = V :=
  funext fun ω => hV _ _ (congrFun h ω)
theorem w857777 (g : w328301) (Z : w131897 → Γ) : w205776 g (w205776 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem w037094 (g : w328301) (Z : w131897 → Γ) : w205776 g⁻¹ (w205776 g Z) = Z := w857777 g⁻¹ Z
theorem w749974 [Fintype Γ] [AddCommGroup Γ] {E f : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z)
    (hf : w704569 f Z) : ∃ g : w328301, w205776 g E = (fun ω => E ω + f ω) ∧ w205776 g Z = Z := by
  obtain ⟨κ, hκ⟩ := w493493 hf
  simpa only [Equiv.coe_addRight, ← hκ] using w707265 hE h fun z => Equiv.addRight (κ z)
theorem w696137 [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 (v908891 E₁ E₂))
    (h : Indep (v908891 E₁ E₂) Z) (h₁ : w704569 f₁ Z) (h₂ : w704569 f₂ Z) : ∃ g : w328301,
      w205776 g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ w205776 g E₂ = (fun ω => E₂ ω + f₂ ω) ∧ w205776 g Z = Z := by
  obtain ⟨g, hg, w512847⟩ := w749974 hE h (w810160 h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω), w512847⟩
theorem w855205 [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') : ∃ g : w328301, w205776 g E = E' :=
  conj' h.1 h'.1 (w664926 h h')
theorem w082672 [Fintype Γ] [AddCommGroup Γ] {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 fun ω => E ω + E' ω :=
  (shift (w250976.1 h).1 (w250976.1 h).2.2 (w656511 _)).1
theorem w426155 {A : w131897 → Γ} {B : w131897 → Δ} {Z : w131897 → Θ} (hAB : Indep A B) (h : Indep (v908891 A B) Z) :
    Indep A (v908891 B Z) :=
  w667195 (h.symm.v084743 hAB).2 (w810160 (w240671 _ _) (w918754 _ _))

variable {K : Type} [Field K] {W : w058570 K}
theorem w315389 [Fintype Γ] {x : (w131897 → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem w005887 {Z : w131897 → Γ} {x y : W.M.F} (hx : v050344 Z x) (hy : v050344 Z y) : v050344 Z (x ⊞₂ y) :=
  (w140289 Z).1.box _ hx _ hy
theorem w979112 {Z : w131897 → Γ} {x : W.M.F} (hx : v050344 Z x) (c : ℝ≥0) : v050344 Z (c • x) := (w140289 Z).1.smul c _ hx
theorem w348128 (Z : w131897 → Γ) (u : W.M.F) : v050344 Z (w831599 Z u) := w441289 ((w140289 Z).1.w014900 (w140289 Z).2) u
theorem w207485 (Z : w131897 → Γ) (u u' : W.M.F) : dist (w831599 Z u) (w831599 Z u') ≤ dist u u' := by
  simpa [w831599] using (w576907 ((w140289 Z).1.w014900 (w140289 Z).2)).dist_le_mul u u'
theorem w188791 (u u' : W.M.F) : w225675 (w962033 u) ≤ w225675 (w962033 u') + dist u u' := by
  have w994276 : dist (w962033 u) (w962033 u') ≤ dist u u' := by
    simpa [w962033] using (w576907 (w070370.1.w014900 w070370.2)).dist_le_mul u u'
  rw [w225675, w225675]
  linarith [dist_triangle (w962033 u) (w962033 u') 0]
theorem w478103 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using w933315 x y x' y
theorem w834225 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using w933315 x y x y'
theorem w342624 (x y : W.M.F) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by simpa [w225675] using w933315 x y 0 0
theorem w283960 {g : w328301} {Z : w131897 → Γ} (h : w704569 (w205776 g Z) Z) (h' : w704569 Z (w205776 g Z)) (u : W.M.F) :
    dist (g • w831599 Z u) (w831599 Z u) ≤ dist (g • u) u := by
  rw [w622988, w542026 h h']
  exact w207485 Z _ _
theorem w507686 {Z : w131897 → Γ} {V : w131897 → Δ} {E : w131897 → Θ} (h : Indep V Z) (hE : w704569 E Z) {u : W.M.F}
    (hu : v050344 (v908891 V E) u) : w831599 Z u = w831599 E u := w067924 (w612389 h hE) hE hu

section Order
variable [Fintype Γ]
theorem w469146 {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : w131897 → Γ} (hE : w369767 E) (w745764 : w369767 E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := w855205 hE w745764
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem w208704 {δ : ℝ} {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : w131897 → Γ}
    (hE : w369767 (v908891 E E')) (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : w838105 δ x y := by
  intro E₁ E₁' w371426
  obtain ⟨g, hg⟩ := w855205 hE w371426
  obtain rfl : w205776 g E = E₁ := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : w205776 g E' = E₁' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨u, u', -⟩ := w250976.1 hE
  have sum : g • x (fun ω => E ω + E' ω) = x fun ω => w205776 g E ω + w205776 g E' ω := hx g _ (w082672 hE)
  rwa [← sum, ← hx g E u, ← hy g E' u', ← w497732, ← w497732, _root_.dist_smul]
theorem w622291 {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {Z : w131897 → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : w074979 δ x Z f y) (g : w328301) : w074979 δ x (w205776 g Z) f (g • y) := by
  intro E hE hi
  have w745764 := hE.w205776 g⁻¹
  have hi' : Indep (w205776 g⁻¹ E) Z := w037094 g Z ▸ hi.w205776 g⁻¹
  have sum : g • x (fun ω => w205776 g⁻¹ E ω + f (Z ω)) = x fun ω => w205776 g (w205776 g⁻¹ E) ω + f (w205776 g Z ω) :=
    hx g _ (shift (f := f ∘ Z) w745764 hi' fun _ _ e => congrArg f e).1
  have := h _ w745764 hi'
  rwa [← _root_.dist_smul g, w497732, w497732, sum, hx g _ w745764, w857777] at this

variable [W.IsDense]
theorem w963759 {δ τ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : w838105 δ x fun E => ϱ • w851296 W E) {E E' : w131897 → Γ} (hE : w369767 E) (w745764 : w369767 E')
    (hτ : v780494 (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have loc : Loc fun ω => E ω - E' ω := (hE.1.v908891 w745764.1).w966344 (by w539688)
  have w176568 := w304879 loc 0
  simp only [sub_ne_zero] at w176568
  have h0 := w814336 fun ω => E ω ≠ E' ω
  have mono : Real.binEntropy (v780494 fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  refine (v974137 hx h hE w745764).trans ?_
  have := Real.log_natCast_nonneg (Fintype.card Γ)
  gcongr
  refine w176568.trans ?_
  gcongr
theorem w823887 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (h : Le x (w851296 W)) {E : w131897 → Γ} (hE : w369767 E) :
    w225675 (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := w647718 hx.eqv w236607 (v171196.1 h) hE
  rw [(w999140 _).1 (hx.w252960 E hE), w986523, add_zero, add_zero] at this
  rwa [← hE.H, ← w761826 (W := W) hE.1, Real.sqrt_sq (w603083 _)]
end Order

def w631239 (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ

variable [W.IsDense]
theorem w631239.w305471 [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : w631239 Γ τ κ) {x : (w131897 → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : w838105 δ x fun E => ϱ • w851296 W E) {E E' : w131897 → Γ} (hE : w369767 E) (w745764 : w369767 E')
    (hτ : v780494 (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  refine (w963759 hx h hE w745764 hτ hF.1).trans ?_
  rw [mul_comm 4, mul_assoc]
  gcongr
  exact hF.2
theorem w631239.w734719 [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : w631239 Γ τ κ) {x : (w131897 → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • w851296 W E) {E E' : w131897 → Γ} (hE : w369767 E) (w745764 : w369767 E')
    (hτ : v780494 (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.w305471 hx (v171196.1 h) hE w745764 hτ

theorem w867783 {A : w131897 → Γ} {B : w131897 → Δ} {Z : w131897 → Θ} (hAB : Indep A B) (h : Indep (v908891 A B) Z)
    {a b c d : W.M.F} (w173738 : w521195 a) (fa : v050344 A a) (nb : w521195 b) (fb : v050344 B b) (w249014 : v050344 Z c) (fd : v050344 Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have w571457 : Indep B (v908891 A Z) := w426155 hAB.symm (w838602 h (w810160 (w240671 _ _) (w918754 _ _)))
  have w427552 : v050344 (v908891 A Z) a := fa.mono (w918754 _ _)
  have up : ∀ {u : W.M.F}, v050344 Z u → v050344 (v908891 A Z) u := fun hu => hu.mono (w240671 _ _)
  calc (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = b ⊞₂ (a ⊞₂ (c ⊞₂ d)) := by
        rw [w661912 a b, (w408906 w571457 nb fb w427552 (up (w005887 w249014 fd))).2]
    _ = b ⊞₂ (d ⊞₂ (a ⊞₂ c)) := by
        rw [(w408906 (w838602 h (w918754 _ _)) w173738 fa w249014 fd).2, w661912 _ d]
    _ = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := (w408906 w571457 nb fb (up fd) (w005887 w427552 (up w249014))).2
theorem w639424 {A : w131897 → Γ} {B : w131897 → Δ} {Z : w131897 → Θ} {C : w131897 → Λ} (hAB : Indep A B) (h : Indep (v908891 A B) Z)
    (hC : w704569 C Z) {a b u : W.M.F} (w173738 : w521195 a) (fa : v050344 A a) (nb : w521195 b) (fb : v050344 B b) (hu : v050344 Z u) :
    w831599 (v908891 A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ w831599 C u := by
  have iA := w426155 hAB h
  rw [← (w408906 iA w173738 fa (fb.mono (w918754 _ _)) (hu.mono (w240671 _ _))).2]
  exact w164964 iA (w838602 h (w240671 _ _)) hC w173738 fa nb fb hu

end w849039
end w357961.w080701
