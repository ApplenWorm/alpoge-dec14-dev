module

public import P.M62551
import P.M94947

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w894829
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ Θ Γ' Δ' : Type}

def w074979 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (w131897 → Γ) → W.M.F) (Z : w131897 → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, w369767 E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ
def w838105 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (w131897 → Γ) → W.M.F) : Prop :=
  ∀ E E', w369767 (v908891 E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ
def Le [Fintype Γ] [AddCommGroup Γ] (x y : (w131897 → Γ) → W.M.F) : Prop :=
  ∀ E E', w369767 (v908891 E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'
structure w762319 [Fintype Γ] (x : (w131897 → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  w252960 : ∀ E, w369767 E → w521195 (x E)

variable [W.IsDense]
private theorem w316527 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : w521195 x) (hx : v050344 Z x)
    (hy : v050344 Z' y) (hu : v050344 Z' u) : w530770 (x ⊞₂ y) u = w530770 y u := by
  have zero : w521195 (0 : W.M.F) := fun p _ => (w468558 p).le
  simpa using (w986775 h hN zero ((w360789 x).symm ▸ hN) hx (w140289 Z).1.zero hy hu).2.1

private theorem w313720 {I I' : Finset v642603} (hd : Disjoint I I') {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (w512847 : DependsOn Z (I : Set v642603)) (hZ' : DependsOn Z' (I' : Set v642603)) {x y u : W.M.F} (hx : w964890 I x)
    (hy : w964890 I' y) (hN : w521195 x) (hu : v050344 (v908891 Z Z') u) :
    dist x (w831599 Z x) - w225675 (w962033 y) ≤ dist (x ⊞₂ y) u := by
  have cc := (w140289 (X := W.M.F) Z).1.w014900 (w140289 Z).2
  have w994276 := (w576907 ((w070183 (X := W.M.F) I).1.w014900 (w070183 I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (w497544 I _) (w497544 I _) ≤ _ at w994276
  rw [w766637 hd hN hx hy, w149863 hd w512847 hZ' hu, NNReal.coe_one, one_mul] at w994276
  have w305471 : dist x (w831599 Z x) ≤ dist x (w831599 Z u) := w655158 cc x (w441289 cc u)
  have w881442 := dist_triangle x (x ⊞₂ w962033 y) (w831599 Z u)
  rw [w809199] at w881442
  linarith

theorem w718129 {I I' : Finset v642603} (hd : Disjoint I I') {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : DependsOn Z (I : Set v642603))
    (hZ' : DependsOn Z' (I' : Set v642603)) {x y : W.M.F} (hx : w964890 I x) (hy : w964890 I' y) (hN : w521195 x)
    (hN₀ : w521195 (w831599 Z x)) : dist (w831599 (v908891 Z Z') (x ⊞₂ y)) (w831599 Z x ⊞₂ w831599 Z' y) ^ 2 ≤
      2 * dist x (w831599 Z x) * w225675 (w962033 (w831599 Z' y)) := by
  obtain ⟨cone, closed⟩ := w140289 (X := W.M.F) (v908891 Z Z')
  obtain ⟨fx, w986635, -⟩ := w304560 (w140289 Z).1 (w140289 Z).2 x
  obtain ⟨w971534, w419095, -⟩ := w304560 (w140289 Z').1 (w140289 Z').2 y
  have w322294 := w172433 (w140289 Z).1 (w140289 Z).2 x
  change v050344 Z (w831599 Z x) at fx
  change v050344 Z' (w831599 Z' y) at w971534
  change w530770 x (w831599 Z x) = w225675 (w831599 Z x) ^ 2 at w986635
  change w530770 y (w831599 Z' y) = w225675 (w831599 Z' y) ^ 2 at w419095
  change _ = w225675 (w831599 Z x) ^ 2 + dist x (w831599 Z x) ^ 2 at w322294
  generalize hx₀ : w831599 Z x = x₀ at *
  generalize hy₀ : w831599 Z' y = y₀ at *
  have w520134 := fx.w658189 w512847
  have w165576 := w971534.w658189 hZ'
  have step₁ : w225675 (w831599 (v908891 Z Z') (x ⊞₂ y)) ≤ w225675 (w831599 (v908891 Z Z') (x ⊞₂ y₀)) :=
    w336074 cone closed fun u hu => hy₀ ▸ w968396 hd hZ' hN hx hy fun g J hg r w513829 =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.w238273 r w513829 w512847) ω) (congrFun hg ω))
  have w278090 := w313720 hd w512847 hZ' hx w165576 hN (w441289 (cone.w014900 closed) (x ⊞₂ y₀))
  have w978985 := w172433 cone closed (x ⊞₂ y₀)
  rw [hx₀] at w278090
  rw [w909958, w450247 hd hN hx w165576] at w978985
  have step₂ : w225675 (w831599 (v908891 Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      w225675 x₀ ^ 2 + w225675 y₀ ^ 2 + 2 * dist x x₀ * w225675 (w962033 y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := w603083 (w962033 y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | v050344 (v908891 Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [w831599]
    rcases le_total (dist x x₀) (w225675 (w962033 y₀)) with h | h <;> nlinarith
  have w440857 : w225675 x₀ ^ 2 + w225675 y₀ ^ 2 ≤ w530770 (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := w828581 (x ⊞₂ y) x₀ y₀
    have h₂ := w828581 x₀ x y
    have h₃ := w828581 y₀ x y
    rw [w450247 hd hN₀ w520134 hy, w044525 x₀, w044525 x₀] at h₂
    rw [w044525 y₀, w044525 y₀, w044525 y₀, w450247 hd hN hx w165576] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | v050344 (v908891 Z Z') v} :=
    cone.box _ (fx.mono (w918754 Z Z')) _ (w971534.mono (w240671 Z Z'))
  have w305471 := (w304560 cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [w909958, w450247 hd hN₀ w520134 w165576, dist_comm] at w305471
  have sq := pow_le_pow_left₀ (w603083 _) step₁ 2
  rw [w831599] at sq ⊢
  linarith
theorem w137064 {Z₁ : w131897 → Γ'} {Z₂ : w131897 → Δ'} (h : Indep Z₁ Z₂) {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w704569 Z Z₁)
    (hZ' : w704569 Z' Z₂) {x y : W.M.F} (hx : v050344 Z₁ x) (hy : v050344 Z₂ y) (hN : w521195 x) (hN₀ : w521195 (w831599 Z x)) :
    dist (w831599 (v908891 Z Z') (x ⊞₂ y)) (w831599 Z x ⊞₂ w831599 Z' y) ^ 2 ≤
      2 * dist x (w831599 Z x) * w225675 (w962033 (w831599 Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := w731748 h
  have := w718129 hd (w601567 h₁ (w276712 w512847 g)) (w601567 h₂ (w276712 hZ' g))
    ((hx.smul g).w658189 h₁) ((hy.smul g).w658189 h₂) (hN.g g) (w622988 g Z x ▸ hN₀.g g)
  rwa [← w497732, ← w622988, ← w622988, ← w497732, (w406459 g _).1, _root_.dist_smul g,
    show v908891 (w205776 g Z) (w205776 g Z') = w205776 g (v908891 Z Z') from rfl, ← w622988, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem w845051 {Z : w131897 → Γ} {x : W.M.F} (h : v050344 Z x) : w831599 Z x = x :=
  w999090 ((w140289 Z).1.w014900 (w140289 Z).2) h
theorem w680648 {Z₁ : w131897 → Γ} {Z₃ : w131897 → Θ} {Z : w131897 → Γ'} (h : Indep Z₁ Z₃) (w512847 : w704569 Z Z₃) {x₁ u : W.M.F}
    (n₁ : w521195 x₁) (f₁ : v050344 Z₁ x₁) (hu : v050344 Z₃ u) : w831599 (v908891 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ w831599 Z u := by
  have := w137064 h (w656511 Z₁) w512847 f₁ hu n₁ ((w845051 f₁).symm ▸ n₁)
  rw [w845051 f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem w106827 {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} {Z : w131897 → Γ'} (h : Indep Z₂ Z₃) (w512847 : w704569 Z Z₃) {x₂ u : W.M.F}
    (n₂ : w521195 x₂) (f₂ : v050344 Z₂ x₂) (hu : v050344 Z₃ u) : w831599 Z (x₂ ⊞₂ u) = w831599 Z u :=
  w394038 (w140289 Z).1 (w140289 Z).2 fun _ w573381 => w316527 h n₂ f₂ hu (v050344.mono w573381 w512847)
theorem w164964 {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} {Z : w131897 → Γ'} (h₁ : Indep Z₁ (v908891 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (w512847 : w704569 Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : w521195 x₁) (f₁ : v050344 Z₁ x₁) (n₂ : w521195 x₂) (f₂ : v050344 Z₂ x₂)
    (hu : v050344 Z₃ u) : w831599 (v908891 Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ w831599 Z u := by
  rw [w680648 h₁ (fun _ _ e => w512847 _ _ (congrArg Prod.snd e)) n₁ f₁
    ((w140289 _).1.box _ (f₂.mono (w918754 Z₂ Z₃)) _ (hu.mono (w240671 Z₂ Z₃))), w106827 h₂ w512847 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem v171196 {x y : (w131897 → Γ) → W.M.F} : Le x y ↔ w838105 0 x y := by simp only [Le, w838105, dist_le_zero]
omit [W.IsDense] in
theorem w405072 {δ : ℝ} {x y : (w131897 → Γ) → W.M.F} : w838105 δ x y ↔ ∀ E', w369767 E' → w074979 δ x E' id (y E') :=
  ⟨fun h E' w745764 E hE hi => h E E' (w250976.2 ⟨hE, w745764, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := w250976.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem w423217 {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {Z : w131897 → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : v050344 Z y) {E : w131897 → Γ} (hE : w369767 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : w074979 δ x Z f y := by
  intro E' w745764 hi'
  obtain ⟨g, rfl, keep⟩ := w894829.w855205 hE w745764 hi hi'
  rw [← _root_.dist_smul g, w497732, w497732, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have w043798 : w205776 g (fun ω => E ω + f (Z ω)) = fun ω => w205776 g E ω + f (w205776 g Z ω) := rfl
  rwa [w043798, keep] at h
omit [W.IsDense] in
theorem Le.smul {x y : (w131897 → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← w658576, ← w658576, h E E' hE]
omit [W.IsDense] in
theorem w291415 : Le (w851296 W : (w131897 → Γ) → W.M.F) (w851296 W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := w250976.1 hE
  rw [← (w878789 ind).1, ← (w878789 (shift u ind fun c => c).2).1]
  exact w715882 (w733382 (fun p : Γ × Γ => (p.1 + p.2, p.2)) (v908891 E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem w236607 : w762319 (w851296 W : (w131897 → Γ) → W.M.F) := ⟨w401404, fun _ hE => w386961 hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.v246168 {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ) {E E' : w131897 → Γ}
    (hE : w369767 (v908891 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := w250976.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, w545244⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (w250976.2 ⟨v, u', w545244⟩)).trans ih
theorem w074979.box {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) {Z : w131897 → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : v050344 Z y) (hy' : v050344 Z y') (h : w074979 δ x Z f y) : w074979 δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(w408906 hi (hx.w252960 E hE) (hx.eqv.v062926 hE) hy hy').2,
    (w408906 ind (hx.w252960 _ v) (hx.eqv.v062926 v) hy hy').2]
  exact (w933315 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.w107773 {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ w457498 : ℝ≥0} (h : Le x fun E => ϱ • w851296 W E) (w041845 : ϱ ≤ w457498) :
    Le x fun E => w457498 • w851296 W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le w041845
  rw [← w493080, ← w493080, h E E' hE]
theorem w398690 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (hf : Le x x) {E : w131897 → Γ} (hE : w369767 E) {u : W.M.F}
    (hu : w406324 u) : 0 ≤ w530770 (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := w264918 Γ (hE.1.v908891 (w824000 I).1)
  obtain ⟨v, w545244⟩ := shift hD ind Prod.fst
  have w338389 := hI.mono (w240671 E (w886509 I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (w250976.2 ⟨hE, hD, (w473203 ind).symm⟩)
  have low := w828581 u (x fun ω => D ω + E ω) (x D)
  rw [w044525 u, w044525 u, w044525 u, w145035 w545244 (hx.w252960 _ v) (hx.eqv.v062926 v) w338389,
    w145035 ind (hx.w252960 _ hD) (hx.eqv.v062926 hD) w338389, sum, flat, w661912,
    w316527 ind (hx.w252960 _ hD) (hx.eqv.v062926 hD) ((hx.eqv.v062926 hE).mono (w918754 E _)) w338389] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem w256818 {Z : w131897 → Δ} (w512847 : Loc Z) (ϱ : ℝ≥0) : v050344 Z (ϱ • w851296 W Z) :=
  (w140289 Z).1.smul ϱ _ (w866599 w512847)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem w052725 {D : w131897 → Γ} {T : w131897 → Θ} {Z : w131897 → Δ} (h : Indep D T) (w512847 : w704569 Z T) {a : W.M.F}
    (ha : v050344 T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • w851296 W (v908891 D Z) = (a ⊞₂ ϱ • w851296 W D) ⊞₂ ϱ • w851296 W Z ∧
      a ⊞₂ ϱ • w851296 W (v908891 D Z) = ϱ • w851296 W D ⊞₂ (a ⊞₂ ϱ • w851296 W Z) := by
  have n := (w386961 (W := W) h.1).smul ϱ
  have w001209 := (w256818 (W := W) (h.2.1.w966344 w512847) ϱ).mono w512847
  have e₁ := (w408906 h n (w256818 h.1 ϱ) ha w001209).2
  have e₂ := (w408906 h n (w256818 h.1 ϱ) w001209 ha).2
  rw [← w658576, ← (w878789 (h.mono (w656511 D) w512847)).1, w661912 _ a, w661912 _ a] at e₂
  exact ⟨by rw [← e₂, e₁, w661912 _ a], e₂.symm⟩
private theorem w136657 {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : w838105 δ x fun E => ϱ • w851296 W E) {A D : w131897 → Γ} {Z : w131897 → Δ} (t : v810589 A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • w851296 W (v908891 D Z)) (x A ⊞₂ ϱ • w851296 W (v908891 D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(w052725 t.w638548 (w240671 _ Z) ((hx.v062926 t.w368121).mono (w918754 _ Z)) ϱ).1,
    (w052725 t'.w638548 (w240671 _ Z) ((hx.v062926 t'.w368121).mono (w918754 _ Z)) ϱ).1]
  exact (w933315 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.w405995)
theorem w021879 {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : w838105 δ x fun E => ϱ • w851296 W E)
    {Z : w131897 → Δ} (w512847 : Loc Z) (κ : Δ → Γ) : w074979 (2 * δ) x Z κ (ϱ • w851296 W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := w445927 hE hi
  have w785037 := w136657 hx h t
  have move₂ := w136657 hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have w118672 : w851296 W (v908891 (fun ω => D ω + -κ (Z ω)) Z) = w851296 W (v908891 D Z) :=
    w715882 (w733382 (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (v908891 D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [w118672, sum] at move₂
  have f₁ : v050344 (v908891 E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.v062926 (shift hE hi κ).1).mono (w733382 (fun p : Γ × Δ => p.1 + κ p.2) (v908891 E Z))
  have f₂ : v050344 (v908891 E Z) (x E) := (hx.v062926 hE).mono (w918754 E Z)
  have w001209 := (w256818 (W := W) w512847 ϱ).mono (w240671 E Z)
  rw [← (w408906 t.w638548 ((w386961 t.w947007.1).smul ϱ) (w256818 t.w947007.1 ϱ)
      ((w140289 _).1.box _ f₁ _ w001209) ((w140289 _).1.box _ f₂ _ w001209)).1,
    ← (w052725 t.w638548 (w240671 E Z) f₁ ϱ).2, ← (w052725 t.w638548 (w240671 E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem w548543 {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • w851296 W E) {E : w131897 → Γ}
    {Z : w131897 → Δ} (hE : w369767 E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • w851296 W Z = x E ⊞₂ ϱ • w851296 W Z :=
  dist_le_zero.1 ((w021879 hx (v171196.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem w007543 {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) {A D : w131897 → Γ} {Z : w131897 → Δ}
    {z : W.M.F} (hz : v050344 Z z) (t : v810589 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.v062926 t.w368121).mono (w918754 A Z)
  have w001209 := hz.mono (w240671 A Z)
  have n := hy.w252960 D t.w947007
  have w971534 := hy.eqv.v062926 t.w947007
  exact ⟨by rw [(w408906 t.w638548 n w971534 fx w001209).2, w661912 (y D)],
    by rw [w661912 (x A), (w408906 t.w638548 n w971534 w001209 fx).2]⟩
set_option linter.unusedVariables false in
theorem w062698 {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) (h : Le x y) {Z : w131897 → Δ} (w512847 : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : v050344 Z z) (h' : w074979 0 y Z f z) : w074979 0 x Z f z := by
  have w785037 : ∀ {A D : w131897 → Γ}, v810589 A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(w007543 hx hy hz t).1, (w007543 hx hy hz (t.left Prod.fst)).1, h _ _ t.w405995]
  have move₂ : ∀ {A D : w131897 → Γ}, v810589 A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(w007543 hx hy hz t).2, (w007543 hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.w947007 t.w160686)]
  intro E hE hi
  obtain ⟨D, t⟩ := w445927 hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← w785037 (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      w785037 (t.right f), move₂ t]
  have f₁ : v050344 (v908891 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.v062926 (shift hE hi f).1).mono (w733382 (fun p : Γ × Δ => p.1 + f p.2) (v908891 E Z))
  have w001209 := hz.mono (w240671 E Z)
  rw [← (w408906 t.w638548 (hy.w252960 D t.w947007) (hy.eqv.v062926 t.w947007) ((w140289 _).1.box _ f₁ _ w001209)
    ((w140289 _).1.box _ ((hx.v062926 hE).mono (w918754 E Z)) _ w001209)).1, comm, dist_self]
theorem Le.trans {x y z : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) (hz : Eqv z) (h : Le x y) (h' : Le y z) :
    Le x z := v171196.2 (w405072.2 fun E hE => w062698 hx hy h hE.1 (hz.v062926 hE) (w405072.1 (v171196.1 h') E hE))

omit [W.IsDense] in
private theorem w639491 {D V : w131897 → Γ} (hD : w369767 D) (hV : Loc V) (hD' : w369767 fun ω => D ω + V ω) :
    dist (w851296 W fun ω => D ω + V ω) (w851296 W D) ≤ 2 * √(H V) := by
  have w802733 : H (v908891 (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (w899499 (hD.1.v908891 hV) (w733382 (fun p : Γ × Γ => (p.1 + p.2, p.1)) (v908891 D V))).trans (w011795 hD.1 hV)
  have w118672 : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (v908891 (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := w626059 (W := W) hD'.1 hD.1
  rw [w118672] at this
  linarith
theorem v974137 {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : w838105 δ x fun E => ϱ • w851296 W E)
    {E₁ E₂ : w131897 → Γ} (h₁ : w369767 E₁) (h₂ : w369767 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := w264918 Γ (h₁.1.v908891 h₂.1)
  obtain ⟨hD', w545244⟩ := shift hD ind fun p => p.1 - p.2
  have w305471 := w639491 (W := W) hD ((h₁.1.v908891 h₂.1).comp fun p => p.1 - p.2) hD'
  have w785037 := h E₁ D (w250976.2 ⟨h₁, hD, (w473203 ind).symm⟩)
  have move₂ := h E₂ _ (w250976.2 ⟨h₂, hD', (w067952 w545244).symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • w851296 W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • w851296 W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (w933315 _ _ _ _).trans (by
      rw [dist_self, zero_add, w903466.v039638]
      exact mul_le_mul_of_nonneg_left w305471 ϱ.2)
  have cancel := (w408906 ind ((w386961 (W := W) hD.1).smul ϱ) (w256818 hD.1 ϱ)
    ((hx.v062926 h₁).mono (w918754 E₁ E₂)) ((hx.v062926 h₂).mono (w240671 E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, w661912 _ (x E₁), w661912 _ (x E₂)]
  have w525385 := dist_triangle_left (x E₁ ⊞₂ ϱ • w851296 W D) (x E₂ ⊞₂ ϱ • w851296 W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • w851296 W D)
  have w041236 := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • w851296 W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • w851296 W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • w851296 W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • w851296 W D)
  have w777453 := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem w504155 {δ : ℝ} {q : (w131897 → Γ) → W.M.F} (hq : w762319 q) {ϱ : ℝ≥0} (h : Le q fun E => ϱ • w851296 W E) {Z : w131897 → Δ}
    (w512847 : Loc Z) {f : Δ → Γ} (hf : w369767 (f ∘ Z)) {y : W.M.F} (hy : v050344 Z y) (h' : w074979 δ q Z f y) :
    w225675 (q (f ∘ Z)) ^ 2 - δ * w225675 (q (f ∘ Z)) ≤ w530770 (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := w264918 Γ w512847
  obtain ⟨hS, w545244⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.w503276 ind
  have w733864 : v050344 Z (q (f ∘ Z)) := (hq.eqv.v062926 hf).mono (w733382 f Z)
  have flat := h (f ∘ Z) E (w250976.2 ⟨hf, hE, (ind.mono (w656511 E) (w733382 f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : w225675 s = w225675 (q (f ∘ Z)) := hs ▸ w973782 hq.eqv hS hf
  have low := w828581 s s y
  have w775305 : w530770 s y = 0 := hs ▸ w145035 w545244 (hq.w252960 _ hS) (hq.eqv.v062926 hS) hy
  have w994276 := (w000746 s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (w603083 s))
  rw [w206583, w775305, norm] at low
  rw [norm] at w994276
  have up := w828581 (q E ⊞₂ y) s (ϱ • w851296 W E)
  have off : ∀ v : W.M.F, v050344 Z v → w478944 (B.top W) (B.v480196 W) v := fun v w573381 =>
    (B.w224517.w584887 v).1 (w036615.w043260 (w573381.v187697 hB'))
  have w403448 : w478944 (B.top W) (B.v480196 W) (q E ⊞₂ y) :=
    w478944.box B.w224517 ((B.w224517.w584887 _).1 (w036615.w626181 ((hq.eqv.v062926 hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, w478944.w828581 (w586972 B.w224517 ϱ) ((off _ w733864).v391426 ϱ) (w403448.v391426 ϱ),
    w316527 ind (hq.w252960 E hE) (hq.eqv.v062926 hE) hy w733864, w044525 _ s, w044525 y] at up
  linarith
theorem w647718 {δ : ℝ} {y q : (w131897 → Γ) → W.M.F} (hy : Eqv y) (hq : w762319 q) (h : w838105 δ y q) {E : w131897 → Γ} (hE : w369767 E) :
    w225675 (y E) ≤ w225675 (q E) + w225675 (w962033 (y E)) + δ := by
  obtain ⟨E', w745764, ind⟩ := w264918 Γ hE.1
  obtain ⟨hS, w779696⟩ := shift hE ind.symm fun c => c
  have w887928 : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift w745764 ind fun c => c).2.symm
  have n := hq.w252960 E' w745764
  have w733864 := hq.eqv.v062926 w745764
  have w067924 : ∀ v : W.M.F, v050344 (fun ω => E ω + E' ω) v → w610132 (w831599 E v) := fun v w573381 => by
    rw [w821894 w887928 w573381]
    exact fun g => (w406459 g v).2
  have key := v224196 w070370.1 w070370.2 (w140289 E).1 (w140289 E).2 (w140289 fun ω => E ω + E' ω).1
    (w140289 _).2 w067924 (q E' ⊞₂ y E)
  change w225675 (w831599 E _) ^ 2 + w225675 (w831599 _ _) ^ 2 ≤ _ + w225675 (w962033 _) ^ 2 at key
  rw [w106827 ind (w656511 E) n w733864 (hy.v062926 hE), w845051 (hy.v062926 hE), (w025576 ind n w733864 (hy.v062926 hE)).1,
    w909958, w145035 ind n w733864 (hy.v062926 hE), w973782 hq.eqv w745764 hE] at key
  have w994276 := (w576907 ((w140289 (X := W.M.F) fun ω => E ω + E' ω).1.w014900 (w140289 _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (w831599 _ _) (w831599 _ _) ≤ _ at w994276
  have w305471 := h E E' (w250976.2 ⟨hE, w745764, ind.symm⟩)
  rw [w661912 _ (q E'), w661912 _ (q E')] at w305471
  rw [w106827 w779696.symm (w656511 _) n w733864 (hy.v062926 hS), w845051 (hy.v062926 hS), NNReal.coe_one, one_mul] at w994276
  have w881442 := dist_triangle (y fun ω => E ω + E' ω) (w831599 (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have w118672 := w973782 hy hS hE
  have short : w225675 (w831599 (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ w225675 (q E) + w225675 (w962033 (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (w603083 (q E)) (w603083 (w962033 (y E)))])
      (add_nonneg (w603083 _) (w603083 _)) |>.2
  change w225675 _ ≤ _ + w225675 _ at w881442
  linarith

end w357961.w080701
