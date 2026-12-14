module

public import P.M66966

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w631581
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}
variable {A B C W X Y Z : v287062 a}
theorem w902473 (A B : v287062 a) : w087324 A B = w087324 B A := w044525 _ _
theorem w946482 (A : v287062 a) : w087324 A A = w225675 (A.f 0) ^ 2 := w206583 _
theorem w400360 (A : v287062 a) : 0 ≤ w087324 A A := by rw [w946482]; positivity
theorem w286814 (c : ℝ≥0) (A B : v287062 a) : w087324 (c • A) B = c * w087324 A B :=
  w126598 c _ _
theorem w659325 (c : ℝ≥0) (A B : v287062 a) : w087324 A (c • B) = c * w087324 A B :=
  w659468 c _ _
theorem w885603 {A' B' : v287062 a} (h : Eqv A A') (h' : Eqv B B') : w087324 A B = w087324 A' B' := by
  rw [w087324, w087324, h.1, h'.1]
theorem w759140 (A : v287062 a) : Eqv A A := ⟨rfl, rfl⟩
theorem w136838 (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem w104452 (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem w315389 (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem v107752 {Z' : v287062 a} (h : w499469 X Y Z) (h' : w499469 X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem w915175 (h : v874542 A B) (c : ℝ≥0) : v874542 (c • A) B := by
  simpa only [v287062.v660773] using h.smul c 1
theorem w017564 (h : v874542 A B) (c : ℝ≥0) : v874542 A (c • B) := by
  simpa only [v287062.v660773] using h.smul 1 c
theorem w225392 (h : w499469 X Y Z) (hX : v874542 X W) (hY : v874542 Y W) :
    w087324 W Z = w087324 W X + w087324 W Y := by
  rw [w902473 W Z, h.w087324 hX hY, w902473 X, w902473 Y]
theorem w302011 (h : w499469 X Y Z) : v874542 Z X := (Le.v670676 ⟨Y, h⟩).symm
theorem w692222 (h : w499469 X Y Z) : v874542 Z Y := w302011 h.symm
theorem w915120 (A B : v287062 a) :
    dist (A.f 0) (B.f 0) ^ 2 = w087324 A A + w087324 B B - 2 * w087324 A B := by
  rw [v758105, w946482, w946482]
theorem w991341 (h : v874542 A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [v758105, v758105, A.w944535 (w689043 0), B.w944535 (w689043 0),
      h.w317515 (w689043 0)])
theorem w972591 (h : v874542 A B) (h0 : w087324 A A + w087324 B B - 2 * w087324 A B ≤ 0) : Eqv A B := by
  have e : A.f 0 = B.f 0 := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (w915120 A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [w991341 h, e, dist_self])⟩
theorem w059087 {X' Y' Z' : v287062 a} (h : w499469 X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (w512847 : Eqv Z Z') : w499469 X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← w512847.1, ← hX.1, ← hY.1]; exact h.2.1,
    by rw [← w512847.2, ← hX.2, ← hY.2]; exact h.2.2⟩
theorem w616445 (hAB : v874542 A B) (hAC : v874542 A C) (hBC : v874542 B C)
    (h₁ : w087324 C A = w087324 A A + w087324 B A) (h₂ : w087324 C B = w087324 A B + w087324 B B)
    (h₃ : w087324 C C = w087324 A C + w087324 B C) : w499469 A B C := by
  have s := w467018 hAB
  have e := w972591 (s.v670676 hAC hBC).symm (by
    linarith [w225392 s hAC hBC, s.w087324 A.w863753 hAB.symm, s.w087324 hAB B.w863753,
      w225392 s (w302011 s).symm (w692222 s).symm, w902473 A C,
      w902473 B C])
  exact ⟨hAB, e.1, e.2⟩
theorem w626175 (h : v874542 A B) : w499469 A ((0 : ℝ≥0) • B) A :=
  ⟨w017564 h 0, by simp, by simp⟩
theorem w494490 (h : v874542 A B) (h0 : w087324 A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  w972591 (w017564 h 0) (by simpa [w286814, w659325] using h0)
theorem w133231 {P D D' V R R' : v287062 a} (h : w499469 P D R) (h' : w499469 P D' R')
    (hV : w499469 R V R') : w499469 D V D' := by
  have w161318 := (hV.w748853 (w302011 h) (w302011 h')).symm
  have w149565 := h.w748853 w161318 hV.1
  have w704827 := (h'.w748853 h.1 (h.w748853 (w302011 h').symm
    (w302011 hV).symm).symm).symm
  have w077281 := (h'.w748853 w161318 (w692222 hV)).symm
  have lin : ∀ U, v874542 P U → v874542 D U → v874542 V U → v874542 D' U →
      w087324 D' U = w087324 D U + w087324 V U := fun U hP hD hV' hD' => by
    have hR := h.v670676 hP hD
    linarith [hV.w087324 hR hV', h.w087324 hP hD, h'.w087324 hP hD']
  exact w616445 w149565 w704827 w077281 (lin D h.1 D.w863753 w149565.symm w704827.symm)
    (lin V w161318 w149565 V.w863753 w077281.symm)
    (lin D' h'.1 w704827 w077281 D'.w863753)
private theorem w826453 {E : Type*} [MetricSpace E] [w903466 E] [v767560 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => w530770 (x n) (y n)) atTop (𝓝 (w530770 x' y')) := by
  simpa only [Function.comp_def] using (w491093.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem w369078 {E : Type*} [MetricSpace E] [w903466 E] [v767560 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using
    (w903466.w327532.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def w977758 (A : ℕ → v287062 a) (B : v287062 a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem v506958 (B : v287062 a) : w977758 (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem w977758.w087324 {A : ℕ → v287062 a} (h : w977758 A B) (W : v287062 a) :
    Tendsto (fun n => w087324 (A n) W) atTop (𝓝 (w087324 B W)) := w826453 h.1 tendsto_const_nhds
theorem w977758.w946482 {A : ℕ → v287062 a} (h : w977758 A B) :
    Tendsto (fun n => v287062.w087324 (A n) (A n)) atTop (𝓝 (v287062.w087324 B B)) := w826453 h.1 h.1
theorem w977758.shift {A : ℕ → v287062 a} (h : w977758 A B) (k : ℕ) : w977758 (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem w589713 {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → v287062 a} (hc : Tendsto c atTop (𝓝 c'))
    (h : w977758 A B) : w977758 (fun n => c n • A n) (c' • B) :=
  ⟨(w903466.v984805.tendsto _).comp (hc.prodMk_nhds h.1),
    (w903466.v984805.tendsto _).comp (hc.prodMk_nhds h.2)⟩
theorem w500075 {X Y Z : ℕ → v287062 a} {X' Y' Z' : v287062 a} (h : ∀ n, w499469 (X n) (Y n) (Z n))
    (h' : w499469 X' Y' Z') (hX : w977758 X X') (hY : w977758 Y Y') : w977758 Z Z' := by
  rw [w977758, h'.2.1, h'.2.2]
  exact ⟨(w369078 hX.1 hY.1).congr fun n => (h n).2.1.symm,
    (w369078 hX.2 hY.2).congr fun n => (h n).2.2.symm⟩
theorem w152813 {X Y : ℕ → v287062 a} {X' Y' : v287062 a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (w477127 : ∀ m n, v874542 (X m) (X n)) (hXY : ∀ m n, v874542 (X m) (Y n))
    (w294601 : ∀ m n, v874542 (Y m) (Y n)) (hX : w977758 X X') (hY : w977758 Y Y') : Le X' Y' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact Le.w878232 (X := fun n => X (n + N)) (Y := fun n => Y (n + N))
    (fun n => hN _ (Nat.le_add_left N n)) (fun _ _ => w477127 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => w294601 _ _) (hX.shift N) (hY.shift N)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem w109553 {R D π : v287062 a} (hX : w499469 R D X) (hA : w499469 R C A) (w493827 : v874542 X A)
    (hR : v874542 R π) (w520685 : v874542 X π) (w976363 : v874542 A π) :
    w219913 X A π ≤ (w087324 X π - w087324 A π) / 2 + w087324 C π := by
  have hRA := (w302011 hA).symm
  have hDA := hX.w748853 hRA w493827
  have w372603 := hX.w748853 hR w520685; have w029070 := hA.w748853 hR w976363
  have sub := w378000 hX (w626175 hDA.symm) hRA (w017564 hX.1 0) hDA
    (w017564 D.w863753 0) π
  rw [w340639 R A, w818368 hA w029070, w818368 (w626175 D.w863753).symm w372603] at sub
  linarith [hX.w087324 hR w372603, hA.w087324 hR w029070]
theorem w783518 (h : A.w775541) : A.S ^ 2 = (p - 1) ^ 2 * w087324 A A / 2 := by
  classical
  have e := A.w863753.w320822 OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, w206583] at e
  rw [show A.S = _ from h, mul_pow, e]; ring
theorem w571134 [IsAlgClosed K] (hM : M.v296260 = 1) {P R : v287062 a} (hP : P.w775541)
    (hR : R.w775541) (h : v874542 P R) : (p + 1) * w087324 P R ≤ p * w087324 P P + w087324 R R := by
  have le : P.S ^ 2 ≤ w938749 P R ^ 2 := pow_le_pow_left₀ (w603083 _) (w702726 hM P hR) 2
  rw [w783518 hP, w621962 h, ← w946482, ← w946482] at le
  linear_combination (1 / 2 : ℝ) * le
end w357961.w080701.w631581
