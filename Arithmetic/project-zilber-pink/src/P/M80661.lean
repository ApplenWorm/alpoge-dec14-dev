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

private theorem w731093 (x y x' y' : W.M.F) :
    w530770 x x' + w530770 x y' + (w530770 y x' + w530770 y y') ≤ w530770 (x ⊞₂ y) (x' ⊞₂ y') := by
  have h1 := w828581 (x ⊞₂ y) x' y'
  have h2 := w828581 x' x y
  have h3 := w828581 y' x y
  rw [w044525 (x ⊞₂ y) x', w044525 (x ⊞₂ y) y'] at h1
  linarith [w044525 x' x, w044525 x' y, w044525 y' x, w044525 y' y]

private theorem w669704 : w521195 (0 : W.M.F) := fun p _ => by simp [w530770, w225675, dist_comm]

private theorem w667420 {Γ : Type} {Z : w131897 → Γ} {I I' : Finset v642603} {g : w328301}
    (w512847 : DependsOn Z ↑I) (hg : Renaming (↑g) I') (w005810 : Disjoint I I') : w205776 g Z = Z := by
  funext ω
  refine w512847 fun i hi => ?_
  have h := hg.1 ((g : Equiv.Perm w131897).symm ω)
  simp only [Equiv.apply_symm_apply] at h
  exact (congrFun h ⟨i, Finset.disjoint_left.mp w005810 hi⟩).symm

private theorem w577614 {Γ : Type} (Z : w131897 → Γ) (y : W.M.F) : v050344 Z (w831599 Z y) ∧ w530770 y
    (w831599 Z y) = w225675 (w831599 Z y) ^ 2 ∧ w225675 y ^ 2 = w225675 (w831599 Z y) ^ 2 + dist y (w831599 Z y) ^ 2 :=
  have h := w304560 (w140289 (X := W.M.F) Z).1 (w140289 Z).2 y
  ⟨h.1, h.2.1, w894829.w172433 (w140289 Z).1 (w140289 Z).2 y⟩

private theorem w890222 {Γ : Type} (Z : w131897 → Γ) : v767560.w248633 {p : W.M.F | v050344 Z p} :=
  w848504.w014900 (w140289 Z).1 (w140289 Z).2

private theorem w665673 {α β : Type} {X : w131897 → α} {Y : w131897 → β} (F : β → α)
    (h : ∀ ω, X ω = F (Y ω)) : w704569 X Y := fun ω ω' e => by rw [h, h, e]

private theorem w336888 [W.IsDense] [Fintype Γ] {x y : (w131897 → Γ) → W.M.F}
    (hx : Eqv x) (hy : w762319 y)
    {A D : w131897 → Γ} {Z : w131897 → Δ} (h : w894829.v810589 A D Z) {z : W.M.F} (hz : v050344 Z z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = x A ⊞₂ (y D ⊞₂ z) := by
  have hind := (Indep.v084743 h.indA h.w160686).2
  have hxA := v050344.mono (Eqv.v062926 hx h.w368121) (w894829.w918754 A Z)
  have w338755 := v050344.mono hz (w894829.w240671 A Z)
  have c := fun {u v : W.M.F} (hu : v050344 (v908891 A Z) u) (w573381 : v050344 (v908891 A Z) v) =>
    (w408906 hind (hy.w252960 D h.w947007) (Eqv.v062926 hy.eqv h.w947007) hu w573381).2
  exact ⟨by rw [c hxA w338755, w661912 (y D)], by rw [w661912 (x A) z, c w338755 hxA, w661912 _ (x A)]⟩

private theorem w656376 [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {a b : ℝ}
    {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) (hxy : w838105 a x y) {Z : w131897 → Δ} {f : Δ → Γ}
    {z : W.M.F} (hz : v050344 Z z) (hyz : w074979 b y Z f z) : w074979 (2 * a + 2 * b) x Z f z := by
  intro E hE w478534
  obtain ⟨D, hD⟩ := w894829.w445927 hE w478534
  have w492350 := hyz D hD.w947007 hD.w160686
  have hm := w894829.v810589.left hD fun p => -p.1
  have hp := w894829.v810589.left hD fun p => f p.2
  dsimp only at hm hp
  have hm' := w894829.v810589.right hm f
  have hp' := w894829.v810589.right hp f
  have s1 := hxy _ D (w894829.v810589.w405995 hm)
  have w624511 := hxy _ _ (w894829.v810589.w405995 hm')
  simp only [add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left] at s1 w624511
  set w842049 : w131897 → Γ := fun ω => E ω + -D ω
  set w988864 : w131897 → Γ := fun ω => E ω + f (Z ω)
  set D' : w131897 → Γ := fun ω => D ω + f (Z ω)
  have reg := fun {A D''} (h : w894829.v810589 A D'' Z) => w336888 hx hy h hz
  have d1 := w933315 (x w988864) (y D ⊞₂ z) (x w988864) (y D' ⊞₂ z)
  have d2 := w933315 (x w988864 ⊞₂ y D') z (x w842049 ⊞₂ y D') z
  have d3 := w933315 (x w842049) (y D' ⊞₂ z) (x w842049) (y D ⊞₂ z)
  have w485701 := w933315 (x w842049 ⊞₂ y D) z (x E ⊞₂ y D) z
  rw [← (reg hp).2, ← (reg hp').2] at d1
  rw [← (reg hp').1, ← (reg hm').1] at d2
  rw [← (reg hm').2, ← (reg hm).2] at d3
  rw [← (reg hm).1, ← (reg hD).1] at w485701
  simp only [dist_self, add_zero, zero_add] at d1 d2 d3 w485701
  have w332046 := v050344.mono hz (w894829.w240671 E Z)
  have hxE := v050344.mono (Eqv.v062926 hx hE) (w894829.w918754 E Z)
  have hxF := v050344.mono (Eqv.v062926 hx hp.w368121)
    (w894829.w733382 (fun p : Γ × Δ => p.1 + f p.2) (v908891 E Z))
  rw [← (w408906 (Indep.v084743 hD.indA hD.w160686).2 (hy.w252960 D hD.w947007)
    (Eqv.v062926 hy.eqv hD.w947007) (fun g hg => by rw [w497732, hxF g hg, w332046 g hg])
    (fun g hg => by rw [w497732, hxE g hg, w332046 g hg])).1]
  linarith [dist_triangle4 (y D' ⊞₂ (x w988864 ⊞₂ z)) (y D' ⊞₂ (x w842049 ⊞₂ z)) (y D ⊞₂ (x w842049 ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_triangle (y D ⊞₂ (x w988864 ⊞₂ z)) (y D' ⊞₂ (x w988864 ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_comm (y D ⊞₂ z) (y D' ⊞₂ z), dist_comm (x w842049 ⊞₂ y D) (x E ⊞₂ y D)]

private theorem w680354 [Fintype Γ] (ϱ : NNReal) : w762319 fun E : w131897 → Γ => ϱ • w851296 W E :=
  ⟨fun g E hE => by rw [smul_comm, w401404 g E hE], fun E hE p hp => by
    rw [w126598]
    exact mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg (w386961 hE.1 p hp)⟩

private theorem w700637 [Fintype Γ] [AddCommGroup Γ] (ϱ : NNReal) {Z : w131897 → Δ} (κ : Δ → Γ) :
    w074979 0 (fun E : w131897 → Γ => ϱ • w851296 W E) Z κ (ϱ • w851296 W Z) := by
  intro D hD w733793
  have w990265 := w894829.w733382 (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (v908891 D Z)
  have w387987 := w894829.w733382 (fun p : Γ × Δ => (p.1 - κ p.2, p.2))
    (v908891 (fun ω => D ω + κ (Z ω)) Z)
  simp only [add_sub_cancel_right] at w990265 w387987
  rw [← w903466.w658576, ← w903466.w658576, ← (w878789 (w894829.shift hD w733793 κ).2).1,
    ← (w878789 w733793).1, w715882 (W := W) w990265 w387987, dist_self]

variable [W.IsDense]

theorem w718129 {I I' : Finset v642603} (hd : Disjoint I I') {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (w512847 : DependsOn Z (I : Set v642603)) (hZ' : DependsOn Z' (I' : Set v642603)) {x y : W.M.F}
    (hx : w964890 I x) (hy : w964890 I' y) (hN : w521195 x) (hN₀ : w521195 (w831599 Z x)) :
    dist (w831599 (v908891 Z Z') (x ⊞₂ y)) (w831599 Z x ⊞₂ w831599 Z' y) ^ 2 ≤
      2 * dist x (w831599 Z x) * w225675 (w962033 (w831599 Z' y)) := by
  obtain ⟨hxF, w341531, hxn⟩ := w577614 Z x
  obtain ⟨w726112, w277000, -⟩ := w577614 Z' y
  set x₀ := w831599 Z x
  set y₀ := w831599 Z' y
  set p := w831599 (v908891 Z Z') (x ⊞₂ y₀)
  have w094129 : w964890 I x₀ := w390182 w512847 x
  have w540623 : w964890 I' y₀ := w390182 hZ' y
  have e1 : w530770 x y₀ = 0 := w450247 hd hN hx w540623
  have e2 : w530770 x₀ y₀ = 0 := w450247 hd hN₀ w094129 w540623
  have w694113 : w530770 y x₀ = 0 := by rw [w044525]; exact w450247 hd hN₀ w094129 hy
  obtain ⟨hc, w005232⟩ := w140289 (X := W.M.F) (v908891 Z Z')
  have hu : v050344 (v908891 Z Z') (x₀ ⊞₂ y₀) := hc.box _ (v050344.mono hxF fun _ _ h => congrArg Prod.fst h) _
    (v050344.mono w726112 fun _ _ h => congrArg Prod.snd h)
  have hA : w225675 (w831599 (v908891 Z Z') (x ⊞₂ y)) ≤ w225675 p :=
    w894829.w336074 hc w005232 fun v w573381 => w894829.w968396 hd hZ' hN hx hy
      fun g J hg' hg w513829 => w573381 g (by
        show (fun ω => (w205776 g Z ω, w205776 g Z' ω)) = v908891 Z Z'
        rw [w667420 w512847 hg w513829.symm, hg'])
  have hC : dist x x₀ - w225675 (w962033 y₀) ≤ dist (x ⊞₂ y₀) p := by
    obtain ⟨w906234, w650550⟩ := w070183 (X := W.M.F) I
    have h1 : dist (w497544 I (x ⊞₂ y₀)) (w497544 I p) ≤ dist (x ⊞₂ y₀) p := by
      simpa [w497544] using (v767560.w576907 (w848504.w014900 w906234 w650550)).dist_le_mul _ p
    have w675870 : v050344 (v908891 Z Z') p := (w304560 hc w005232 _).1
    rw [w894829.w766637 hd hN hx w540623, w149863 hd w512847 hZ' w675870] at h1
    obtain ⟨w230147, w951707⟩ := w140289 (X := W.M.F) Z
    have w159613 : dist x x₀ ^ 2 + dist x₀ (w831599 Z p) ^ 2 ≤ dist x (w831599 Z p) ^ 2 :=
      (v767560.w158376 (w848504.w014900 w230147 w951707) x).2 _ (w577614 Z p).1
    have w631905 := dist_triangle x (x ⊞₂ w962033 y₀) (w831599 Z p)
    rw [w903466.w809199] at w631905
    nlinarith [sq_nonneg (dist x₀ (w831599 Z p)), dist_nonneg (x := x) (y := x₀),
      dist_nonneg (x := x) (y := w831599 Z p)]
  have hB : w225675 p ^ 2 ≤ w225675 x₀ ^ 2 + w225675 y₀ ^ 2 + 2 * dist x x₀ * w225675 (w962033 y₀) := by
    have hw : w225675 (x ⊞₂ y₀) ^ 2 = w225675 p ^ 2 + dist (x ⊞₂ y₀) p ^ 2 :=
      w894829.w172433 hc w005232 _
    rw [w909958, e1, hxn] at hw
    rcases le_total (dist x x₀) (w225675 (w962033 y₀)) with h | h <;>
      nlinarith [dist_nonneg (x := x) (y := x₀), w603083 (w962033 y₀),
        dist_nonneg (x := x ⊞₂ y₀) (y := p)]
  have hz : dist (x₀ ⊞₂ y₀) (w831599 (v908891 Z Z') (x ⊞₂ y)) ^ 2 ≤ w225675 (w831599 (v908891 Z Z') (x ⊞₂ y)) ^ 2 -
      (2 * w530770 (x ⊞₂ y) (x₀ ⊞₂ y₀) - w225675 (x₀ ⊞₂ y₀) ^ 2) :=
    (w304560 hc w005232 (x ⊞₂ y)).2.2.2.2 _ hu
  have hip := w731093 x y x₀ y₀
  rw [w341531, e1, w694113, w277000] at hip
  have w916552 : w225675 (x₀ ⊞₂ y₀) ^ 2 = w225675 x₀ ^ 2 + w225675 y₀ ^ 2 := by rw [w909958, e2]; ring
  have hA2 := pow_le_pow_left₀ (w603083 _) hA 2
  rw [dist_comm]
  nlinarith

theorem w137064 {Z₁ : w131897 → Γ'} {Z₂ : w131897 → Δ'} (h : Indep Z₁ Z₂) {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (w512847 : w704569 Z Z₁) (hZ' : w704569 Z' Z₂) {x y : W.M.F} (hx : v050344 Z₁ x) (hy : v050344 Z₂ y) (hN : w521195 x)
    (hN₀ : w521195 (w831599 Z x)) : dist (w831599 (v908891 Z Z') (x ⊞₂ y)) (w831599 Z x ⊞₂ w831599 Z' y) ^ 2 ≤ 2 * dist x
    (w831599 Z x) * w225675 (w962033 (w831599 Z' y)) := by
  obtain ⟨g, I, I', w005810, hI, hI'⟩ := w894829.w731748 h
  have e : ∀ {Γ : Type} (Z : w131897 → Γ) (u : W.M.F), w831599 (w205776 g Z) (g • u) = g • w831599 Z u :=
    fun Z u => (w622988 g Z u).symm
  have h := w718129 (Z := w205776 g Z) (Z' := w205776 g Z') w005810
    (w894829.w601567 hI fun _ _ h => w512847 _ _ h)
    (w894829.w601567 hI' fun _ _ h => hZ' _ _ h)
    ((v050344.smul hx g).w658189 hI) ((v050344.smul hy g).w658189 hI')
    (hN.g g) (e Z x ▸ hN₀.g g)
  rw [← w497732, show v908891 (w205776 g Z) (w205776 g Z') = w205776 g (v908891 Z Z') from rfl, e, e, e, ← w497732,
    (w406459 _ _).1] at h
  simpa only [_root_.dist_smul] using h

theorem w680648 {Z₁ : w131897 → Γ} {Z₃ : w131897 → Θ} {Z : w131897 → Γ'} (h : Indep Z₁ Z₃)
    (w512847 : w704569 Z Z₃) {x₁ u : W.M.F}
    (n₁ : w521195 x₁) (f₁ : v050344 Z₁ x₁) (hu : v050344 Z₃ u) : w831599 (v908891 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ w831599 Z u := by
  have w547274 : w831599 Z₁ x₁ = x₁ := v767560.w999090
      (w848504.w014900 (w140289 Z₁).1 (w140289 Z₁).2) f₁
  have h := w137064 h (fun _ _ h => h) w512847 f₁ hu n₁ (by rw [w547274]; exact n₁)
  rw [w547274, dist_self, mul_zero, zero_mul] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem w106827 {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} {Z : w131897 → Γ'} (h : Indep Z₂ Z₃) (w512847 : w704569 Z Z₃)
    {x₂ u : W.M.F} (n₂ : w521195 x₂) (f₂ : v050344 Z₂ x₂) (hu : v050344 Z₃ u) : w831599 Z (x₂ ⊞₂ u) = w831599 Z u := by
  refine w394038 (w140289 Z).1 (w140289 Z).2 fun v w573381 => ?_
  have h' := (w986775 h n₂ w669704 (by rw [w360789]; exact n₂) f₂ (fun g _ => w834850 g) hu
    (v050344.mono w573381 w512847)).2.1
  rwa [w305512, show w530770 x₂ (0 : W.M.F) = 0 by simp [w530770, w225675], zero_add] at h'

theorem w164964 {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} {Z : w131897 → Γ'}
    (h₁ : Indep Z₁ (v908891 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃) (w512847 : w704569 Z Z₃) {x₁ x₂ u : W.M.F}
    (n₁ : w521195 x₁) (f₁ : v050344 Z₁ x₁) (n₂ : w521195 x₂) (f₂ : v050344 Z₂ x₂) (hu : v050344 Z₃ u) : w831599 (v908891 Z₁ Z)
    (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ w831599 Z u := by
  have hfix : v050344 (v908891 Z₂ Z₃) (x₂ ⊞₂ u) :=
    (w140289 (v908891 Z₂ Z₃)).1.box _ (v050344.mono f₂ fun _ _ h => congrArg Prod.fst h) _
      (v050344.mono hu fun _ _ h => congrArg Prod.snd h)
  rw [w680648 h₁ (fun _ _ h => w512847 _ _ (congrArg Prod.snd h)) n₁ f₁ hfix,
    w106827 h₂ w512847 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem v171196 {x y : (w131897 → Γ) → W.M.F} : Le x y ↔ w838105 0 x y := by
  unfold Le w838105; simp only [dist_le_zero]

omit [W.IsDense] in
theorem w405072 {δ : ℝ} {x y : (w131897 → Γ) → W.M.F} : w838105 δ x y ↔ ∀ E', w369767 E' → w074979 δ x E'
    id (y E') := by
  exact ⟨fun h E' w745764 E hE hind => h E E' (w250976.2 ⟨hE, w745764, hind⟩), fun h E E' w004449 =>
    have ⟨hE, w745764, hind⟩ := w250976.1 w004449
    h E' w745764 E hE hind⟩

omit [W.IsDense] in
theorem w423217 {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {Z : w131897 → Δ} {f : Δ → Γ}
    {y : W.M.F} (hy : v050344 Z y) {E : w131897 → Γ} (hE : w369767 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : w074979 δ x Z f y := by
  intro E' w745764 w773761
  obtain ⟨g, rfl, w455624⟩ := w894829.w855205 hE w745764 hi w773761
  have w573381 : w205776 g (fun ω => E ω + f (Z ω)) = fun ω => w205776 g E ω + f (Z ω) := by
    conv_rhs => rw [← w455624]
    rfl
  rwa [← w573381, ← hx g _ (w894829.shift hE hi f).1, ← hx g E hE, ← hy g w455624,
    ← w497732, ← w497732, _root_.dist_smul]

omit [W.IsDense] in
theorem Le.smul {x y : (w131897 → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le
    (fun E => c • x E) fun E => c • y E := by
  intro E E' hu
  show (c • x _) ⊞₂ (c • y E') = (c • x E) ⊞₂ (c • y E')
  rw [← w903466.w658576, ← w903466.w658576, h E E' hu]

omit [W.IsDense] in
theorem w291415 : Le (w851296 W : (w131897 → Γ) → W.M.F) (w851296 W) := by
  intro E E' hu
  obtain ⟨hE, -, w711157⟩ := w250976.1 hu
  have hs : Indep (fun ω => E ω + E' ω) E' := (w894829.shift hE w711157 id).2
  rw [← (w878789 hs).1, ← (w878789 w711157).1]
  refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;> simp only [v908891, Prod.mk.injEq] at h ⊢
  · exact ⟨by rw [h.1, h.2], h.2⟩
  · exact ⟨add_right_cancel (b := E' ω) (by rw [h.1, h.2]), h.2⟩

set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem w236607 : w762319 (w851296 W : (w131897 → Γ) → W.M.F) := by
  exact ⟨w401404, fun _ hE => w386961 hE.1⟩

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.v246168 {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ)
    {E E' : w131897 → Γ}
    (hE : w369767 (v908891 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hE, w745764, w711157⟩ := w250976.1 hE
    have hs := w894829.shift hE w711157 fun e => m • e
    rw [← ih, ← h (fun ω => E ω + m • E' ω) E' (w250976.2 ⟨hs.1, w745764, hs.2⟩)]
    simp only [succ_nsmul, add_assoc]

theorem w074979.box {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) {Z : w131897 → Δ} {f : Δ → Γ}
    {y y' : W.M.F}
    (hy : v050344 Z y) (hy' : v050344 Z y') (h : w074979 δ x Z f y) : w074979 δ x Z f (y ⊞₂ y') := by
  intro E hE w478534
  have hs := w894829.shift hE w478534 f
  rw [(w408906 hs.2 (hx.w252960 _ hs.1) (Eqv.v062926 hx.eqv hs.1) hy hy').2,
    (w408906 w478534 (hx.w252960 E hE) (Eqv.v062926 hx.eqv hE) hy hy').2]
  exact (w903466.w933315 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE w478534)

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.w107773 {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ w457498 : ℝ≥0} (h : Le x fun E => ϱ • w851296 W E)
    (w041845 : ϱ ≤ w457498) : Le x fun E => w457498 • w851296 W E := by
  intro E E' hu
  obtain ⟨t, rfl⟩ : ∃ t, w457498 = ϱ + t := ⟨w457498 - ϱ, (add_tsub_cancel_of_le w041845).symm⟩
  rw [← w493080, ← w493080]
  exact congrArg (· ⊞₂ (t • w851296 W E')) (h E E' hu)

theorem w398690 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (hf : Le x x) {E : w131897 → Γ}
    (hE : w369767 E) {u : W.M.F} (hu : w406324 u) : 0 ≤ w530770 (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, w793388⟩ := w264918 Γ (Loc.v908891 hE.1 (w063112.w977788 I))
  have hs := w894829.shift hD w793388 fun p => p.1
  have hle := hf E D (w250976.2 ⟨hE, hD, Indep.symm (w894829.w473203 w793388)⟩)
  rw [show (fun ω => E ω + D ω) = fun ω => D ω + E ω from funext fun ω => add_comm _ _] at hle
  have w800715 := w903466.w828581 u (x fun ω => D ω + E ω) (x D)
  rw [w903466.w044525 u, w903466.w044525 u, w145035 (w894829.w067952 hs.2)
      (hx.w252960 _ hs.1) (Eqv.v062926 hx.eqv hs.1) hI, w145035
      (w894829.w067952 w793388) (hx.w252960 D hD) (Eqv.v062926 hx.eqv hD) hI, hle,
    w903466.w661912] at w800715
  have w728137 := (w986775 w793388 (hx.w252960 D hD) w669704
    (by rw [w903466.w360789]; exact hx.w252960 D hD) (Eqv.v062926 hx.eqv hD)
    (fun g _ => w834850 g)
    (v050344.mono (Eqv.v062926 hx.eqv hE) (w894829.w918754 E (w886509 I)))
    (v050344.mono hI (w894829.w240671 E (w886509 I)))).2.1
  rw [w903466.w305512, w903466.w087532, zero_add, w903466.w044525] at w728137
  linarith [w903466.w044525 ((x D) ⊞₂ (x E)) u]

theorem w021879 {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : w838105 δ x fun E => ϱ • w851296 W E)
    {Z : w131897 → Δ} (w512847 : Loc Z) (κ : Δ → Γ) : w074979 (2 * δ) x Z κ (ϱ • w851296 W Z) := by
  simpa using w656376 hx (w680354 ϱ) h
    (fun g hg => by rw [smul_comm, w866599 w512847 g hg]) (w700637 ϱ κ)

theorem w548543 {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • w851296 W E)
    {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (hi : Indep E Z) (κ : Δ → Γ) : x
    (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • w851296 W Z = x E ⊞₂ ϱ • w851296 W Z := by
  simpa using w021879 hx (v171196.1 h) hi.2.1 κ E hE hi

set_option linter.unusedVariables false in
theorem w062698 {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) (h : Le x y) {Z : w131897 → Δ} (w512847 : Loc Z)
    {f : Δ → Γ} {z : W.M.F} (hz : v050344 Z z) (h' : w074979 0 y Z f z) : w074979 0 x Z f z := by
  simpa using w656376 hx hy (v171196.1 h) hz h'

theorem Le.trans {x y z : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) (hz : Eqv z) (h : Le x y)
    (h' : Le y z) : Le x z := by
  refine v171196.2 (w405072.2 fun E hE => ?_)
  simpa using w656376 hx hy (v171196.1 h) (Eqv.v062926 hz hE) (w405072.1 (v171196.1 h') E hE)

theorem v974137 {δ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : w838105 δ x fun E => ϱ • w851296 W E)
    {E₁ E₂ : w131897 → Γ} (h₁ : w369767 E₁) (h₂ : w369767 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have : Nonempty Γ := ⟨0⟩
  have hPl : Loc (v908891 E₁ E₂) := Loc.v908891 h₁.1 h₂.1
  obtain ⟨A, hA, w261986⟩ := w264918 Γ hPl
  have w524750 := Indep.w381272 hA w261986 fun p => Equiv.subLeft p.1
  have w731726 : w369767 fun ω => E₁ ω - A ω := w524750.1
  have w027689 : w369767 fun ω => E₂ ω - A ω := (Indep.w381272 hA w261986 fun p => Equiv.subLeft p.2).1
  have w424931 : ∀ {E : w131897 → Γ}, w369767 E → Indep A E →
      dist (x E ⊞₂ ϱ • w851296 W fun ω => E ω - A ω) (x A ⊞₂ ϱ • w851296 W fun ω => E ω - A ω) ≤ δ := by
    intro E hE w120795
    have h := h A (fun ω => E ω - A ω) <| w369767.comp (w250976.2
      ⟨hA, hE, w120795⟩) (w546029 ((Equiv.refl Γ).prodShear Equiv.subRight))
    rwa [show (fun ω => A ω + (E ω - A ω)) = E from funext fun ω => by abel] at h
  set c₁ := ϱ • w851296 W fun ω => E₁ ω - A ω
  set c₂ := ϱ • w851296 W fun ω => E₂ ω - A ω
  have w651705 : dist (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₁) = dist (x E₁) (x E₂) := by
    rw [w661912 (x E₁), w661912 (x E₂)]
    exact (w408906 w524750.2 ((w680354 ϱ).w252960 _ w731726)
      (fun g hg => by rw [smul_comm, w866599 w731726.1 g hg]) (v050344.mono (Eqv.v062926 hx h₁)
      (w894829.w918754 E₁ E₂)) (v050344.mono (Eqv.v062926 hx h₂) (w894829.w240671 E₁ E₂))).1
  have hVl : Loc fun ω => E₁ ω - E₂ ω := Loc.comp hPl fun p : Γ × Γ => p.1 - p.2
  have hbound : ∀ {Y : w131897 → Γ}, Loc Y →
      w704569 (v908891 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) (v908891 Y fun ω => E₁ ω - E₂ ω) →
      H (v908891 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) ≤ H Y + H fun ω => E₁ ω - E₂ ω :=
    fun hY hf => (w899499 (Loc.v908891 hY hVl) hf).trans (w011795 hY hVl)
  have hb₁ := hbound w027689.1 <| w665673 (fun p => (p.1 + p.2, p.1)) fun ω =>
    Prod.ext (by dsimp only; abel) rfl
  have hb₂ := hbound w731726.1 <| w665673 (fun p => (p.1, p.1 - p.2)) fun ω =>
    Prod.ext rfl (by dsimp only; abel)
  have hc : dist c₁ c₂ ≤ ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := by
    rw [w889043]
    refine mul_le_mul_of_nonneg_left ?_ ϱ.coe_nonneg
    linarith [w626059 (W := W) w731726.1 w027689.1, Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₁),
      Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₂)]
  linarith [dist_triangle4 (x E₁ ⊞₂ c₁) (x A ⊞₂ c₁) (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_triangle (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₂) (x E₂ ⊞₂ c₁), dist_comm (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_comm c₂ c₁, w933315 (x A) c₁ (x A) c₂, w933315 (x E₂) c₂ (x E₂) c₁, dist_self (x A),
    dist_self (x E₂), w424931 h₁ (w894829.w473203 w261986),
    w424931 h₂ (w894829.w067952 w261986)]

theorem w504155 {δ : ℝ} {q : (w131897 → Γ) → W.M.F} (hq : w762319 q) {ϱ : ℝ≥0}
    (h : Le q fun E => ϱ • w851296 W E) {Z : w131897 → Δ} (w512847 : Loc Z) {f : Δ → Γ} (hf : w369767 (f ∘ Z))
    {y : W.M.F} (hy : v050344 Z y) (h' : w074979 δ q Z f y) : w225675 (q (f ∘ Z)) ^ 2 - δ * w225675
    (q (f ∘ Z)) ≤ w530770 (q (f ∘ Z)) y := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨I, hI⟩ := w512847
  obtain ⟨E, J, hIJ, hE, hB⟩ := w945056 Γ I
  have w771924 := w063112.w963161 hB
  have w478534 : Indep E Z := w188743 w771924 hI hIJ.symm
  have hS := w894829.shift hE w478534 f
  have hqV := v050344.mono (Eqv.v062926 hq.eqv hf) (w894829.w733382 f Z)
  have h₁ := (w000746 (q fun ω => E ω + f (Z ω)) _ _).trans
    (mul_le_mul_of_nonneg_left (h' E hE w478534) (w603083 _))
  have h₂ := w828581 (q fun ω => E ω + f (Z ω)) (q fun ω => E ω + f (Z ω)) y
  rw [w206583, w145035 hS.2 (hq.w252960 _ hS.1) (Eqv.v062926 hq.eqv hS.1) hy, add_zero] at h₂
  have w601425 : Indep (f ∘ Z) E := Indep.symm (Indep.mono w478534
    (w894829.w656511 E) (w894829.w733382 f Z))
  have hshift := h (f ∘ Z) E (w250976.2 ⟨hf, hE, w601425⟩)
  simp only [Function.comp_apply, add_comm (f (Z _))] at hshift
  have hO := w036615.w224517 (W := W) (w036615.v114596 J)
  have w520567 := w036615.w626181 (W := W) (B := w036615.v114596 J) (show w964890 J ((1 : w328301)⁻¹ • q E)
    by rw [inv_one, one_smul]; exact (Eqv.v062926 hq.eqv hE).w658189 w771924)
  have w882600 : ∀ {w : W.M.F}, v050344 Z w → (w036615.top W (w036615.v114596 J)).w746031
      (w036615.v480196 W (w036615.v114596 J)) w :=
    fun hw => w036615.w043260 (show w117804 W J ((1 : w328301)⁻¹ • _) by
      rw [inv_one, one_smul]; exact w964890.v187697 (hw.w658189 hI) hIJ.symm)
  have w081924 := (hO.smul ϱ).w828581
    ((hO.smul ϱ).w083920.2 ((hO.w083920.1 (w882600 hqV)).v391426 ϱ))
    ((hO.smul ϱ).w083920.2 ((hO.w083920.1
        (hO.w867545 w520567 (w882600 hy))).v391426 ϱ))
  rw [w036615.Is.top hB] at w081924
  have h₃ := w828581 (q E ⊞₂ y) (q fun ω => E ω + f (Z ω)) (ϱ • w851296 W E)
  rw [hshift, w081924] at h₃
  have w728137 := (w986775 w478534 (hq.w252960 E hE) (fun p _ => by simp [w530770, w225675, dist_comm])
    (by rw [w360789]; exact hq.w252960 E hE) (Eqv.v062926 hq.eqv hE)
    (w822078 (X := W.M.F) {g | w205776 g E = E}).1.zero hy hqV).2.1
  rw [w305512, show w530770 (q E) (0 : W.M.F) = 0 by simp [w530770, w225675]] at w728137
  rw [w894829.w973782 hq.eqv hS.1 hf, w044525 _ (q E ⊞₂ y)] at *
  rw [w044525 (q (f ∘ Z))]
  linarith

theorem w647718 {δ : ℝ} {y q : (w131897 → Γ) → W.M.F} (hy : Eqv y) (hq : w762319 q) (h : w838105 δ y q)
    {E : w131897 → Γ} (hE : w369767 E) : w225675 (y E) ≤ w225675 (q E) + w225675 (w962033 (y E)) + δ := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨E', w745764, w104952⟩ := w264918 Γ hE.1
  have w711157 := Indep.symm w104952
  have hS := w894829.shift hE w711157 fun c => c
  have hS' : Indep (fun ω => E ω + E' ω) E := by
    simpa only [add_comm (E' _)] using (w894829.shift w745764 w104952 fun c => c).2
  have hd := h E E' (w250976.2 ⟨hE, w745764, w711157⟩)
  set F : w131897 → Γ := fun ω => E ω + E' ω
  have w419551 := hq.w252960 E' w745764
  have w674725 := Eqv.v062926 hq.eqv w745764
  have w551031 : ∀ {G : w131897 → Γ}, Indep E' G → v050344 G (y G) → w831599 G (y G ⊞₂ q E') = y G :=
    fun hG w986095 => by
      rw [w661912, w106827 hG (w894829.w656511 _) w419551 w674725 w986095]
      exact v767560.w999090 (w890222 _) w986095
  have hK₀ : w848504 {p : W.M.F | w610132 p} ∧ IsClosed {p : W.M.F | w610132 p} := by
    simpa [w610132] using w822078 (X := W.M.F) Set.univ
  have hK₁ := w822078 (X := W.M.F) {g | w205776 g E = E}
  have hK₂ := w822078 (X := W.M.F) {g | w205776 g F = F}
  have w324516 := v224196 hK₀.1 hK₀.2 hK₁.1 hK₁.2 hK₂.1 hK₂.2 (fun v w573381 => by
      change w831599 E v ∈ {p : W.M.F | w610132 p}
      rw [w821894 (Z' := F) (Indep.symm hS') w573381]
      exact v767560.w441289 (w848504.w014900 hK₀.1 hK₀.2) v) (y E ⊞₂ q E')
  change w225675 (w831599 E (y E ⊞₂ q E')) ^ 2 + w225675 (w831599 F (y E ⊞₂ q E')) ^ 2 ≤
    w225675 (y E ⊞₂ q E') ^ 2 + w225675 (w962033 (y E ⊞₂ q E')) ^ 2 at w324516
  have hp₀ : w962033 (y E ⊞₂ q E') = w962033 (y E) := by
    rw [w661912]; exact (w025576 w104952 w419551 w674725 (Eqv.v062926 hy hE)).1
  have hn : w225675 (y E ⊞₂ q E') ^ 2 = w225675 (y E) ^ 2 + w225675 (q E') ^ 2 := by
    rw [w909958, w044525, w145035 w104952 w419551 w674725 (Eqv.v062926 hy hE)]; ring
  rw [w551031 w104952 (Eqv.v062926 hy hE), hp₀, hn, w894829.w973782 hq.eqv w745764 hE] at w324516
  have hlip := (v767560.w576907 (w890222 (W := W) F)).dist_le_mul (y F ⊞₂ q E') (y E ⊞₂ q E')
  change dist (w831599 F (y F ⊞₂ q E')) (w831599 F (y E ⊞₂ q E')) ≤ 1 * _ at hlip
  rw [one_mul, w551031 (Indep.symm hS.2) (Eqv.v062926 hy hS.1)] at hlip
  have w631905 : w225675 (y F) ≤ w225675 (w831599 F (y E ⊞₂ q E')) + δ := by
    unfold w225675; linarith [dist_triangle (y F) (w831599 F (y E ⊞₂ q E')) 0]
  rw [w894829.w973782 hy hS.1 hE] at w631905
  nlinarith [w603083 (w831599 F (y E ⊞₂ q E')), w603083 (q E), w603083 (w962033 (y E)),
    mul_nonneg (w603083 (q E)) (w603083 (w962033 (y E)))]

end w357961.w080701
