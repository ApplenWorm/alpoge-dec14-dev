module

public import P.M95573
public import P.M88122
import P.M07387
import P.M11041

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.v996350
open w352097

structure w456370 (A : v746865) : Type 1 where
  P : Type
  [w717005 : MetricSpace P]
  [w593578 : v767560 P]
  [w656684 : MulAction w354531 P]
  [w370917 : IsIsometricSMul w354531 P]
  o : P
  w437800 : ∀ g : w354531, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] w456370.w717005 w456370.w593578 w456370.w656684 w456370.w370917

structure w456370.v602443 {A : v746865} (T : w456370 A) : Prop where
  w628312 : ∀ (g : w354531) y, T.ν (g • y) = g • T.ν y
  w623901 : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  w791263 : ∀ y, dist (T.ν y) T.o = w903466.w225675 y.w219048
  w144505 : ∀ y, v767560.w496661 (T.b y)
  w462505 : ∀ y, T.b y T.o = 0
  w110835 : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  w588041 : ∀ (g : w354531) y p, T.b (g • y) (g • p) = T.b y p
  w200129 : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  w908617 : ∀ y z, w903466.w530770 y.w219048 z.w219048 ≤ T.b y (T.ν z)
  w534185 : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + w903466.w225675 y ^ 2 - 2 * T.b y p

namespace w456370.v602443
variable {A : v746865} {T : w456370 A} (h : T.v602443)
include h

theorem w396987 : T.ν 0 = T.o := by
  have e := h.w534185 0 T.o
  simp only [dist_self, h.w462505, w903466.w986523] at e
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := T.o) (y := T.ν 0)])).symm

theorem w384365 (p : T.P) : T.b 0 p = 0 := by
  simpa [w903466.v720974] using h.w110835 0 0 p

theorem w106740 (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have e₁ := h.w200129 y y' p T.o
  have e₂ := h.w200129 y' y p T.o
  have e₃ := h.w200129 y' 0 p q
  have e₄ := h.w200129 y' 0 q p
  simp only [h.w462505, h.w384365, sub_zero, dist_comm y' y, dist_comm q p] at e₁ e₂ e₃ e₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem w459121 (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.w384365] using h.w106740 y 0 p p

end w456370.v602443

variable {R : w913560} (S : v232698 R) (T : ℕ → w456370 S.A)

abbrev w838045 := w857404 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev v930451 := w857404 R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev w977758 := w758492 R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}

theorem v930451.w511011 (g : w675311) (p : v930451 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨C, hC.mono fun i hi => ?_⟩
  rwa [← (T i).w437800 (g i), dist_smul]

def v930451.v481252 (g : w675311) (p : v930451 S T) : v930451 S T := ⟨fun i => g i • p.val i, p.w511011 g⟩
def v930451.v929462 : v930451 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem w423905 (g : w675311) :
    ∃ F : w977758 S T → w977758 S T, ∀ p : v930451 S T, F (w758492.mk p) = w758492.mk (p.v481252 g) := by
  refine (w758492.w364122 (fun i (x : (T i).P) => g i • x) 1
    (fun i => (isometry_smul _ (g i)).lipschitzWith) ⟨0, .of_forall fun i => ?_⟩).imp
    fun F hF p => hF.2 p (p.v481252 g) fun _ => rfl
  simp [(T i).w437800]

def w677758 (g : w675311) : w977758 S T → w977758 S T := (w423905 g).choose

theorem w013954 (g : w675311) (p : v930451 S T) : w677758 g (w758492.mk p) = w758492.mk (p.v481252 g) :=
  (w423905 g).choose_spec p

theorem w699933 (p : w977758 S T) : w677758 1 p = p := by
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  rw [w013954]
  exact w758492.v767143 (.of_forall fun i => one_smul _ (p.val i))

theorem w793830 (g h : w675311) (p : w977758 S T) : w677758 (g * h) p = w677758 g (w677758 h p) := by
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  rw [w013954, w013954, w013954]
  exact w758492.v767143 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))

theorem w677639 (g : w675311) : Isometry (w677758 g : w977758 S T → w977758 S T) := by
  refine Isometry.of_dist_eq fun p q => ?_
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  obtain ⟨q, rfl⟩ := w758492.v011895 q
  rw [w013954, w013954, w758492.v577448, w758492.v577448]
  congr 1
  funext i
  exact congrArg _ (dist_smul (g i) (p.val i) (q.val i))

instance : MulAction w675311 (w977758 S T) where
  smul := w677758
  one_smul := w699933
  mul_smul := w793830
instance : IsIsometricSMul w675311 (w977758 S T) := ⟨w677639⟩

theorem v691370 (g : w675311) (p : v930451 S T) : g • w758492.mk p = w758492.mk (p.v481252 g) := w013954 g p

def w705387 (x : S.w769829) (p : w977758 S T) : ℝ := w973788 R.U fun i =>
  (T i).b ((w758492.v011895 x).choose.val i) ((w758492.v011895 p).choose.val i) /
    (S.lam i : ℝ) ^ 2

private theorem w067017 (i : ℕ) (a c : ℝ) :
    |1 / (S.lam i : ℝ)| * a * (|1 / (S.lam i : ℝ)| * c) = a * c / (S.lam i : ℝ) ^ 2 := by
  rw [mul_mul_mul_comm, ← sq, sq_abs]
  ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).v602443)
include H

theorem w080438 : ∃ F : S.w769829 → w977758 S T, LipschitzWith 1 F ∧
    (∀ y : w838045 S, ∃ p : v930451 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : w838045 S) (p : v930451 S T),
      (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (w758492.mk y) = w758492.mk p := by
  refine w758492.w593112 (fun i => (T i).ν) 1 (H.mono fun i hi a b => ?_)
    ⟨0, H.mono fun i hi => ?_⟩
  · rw [NNReal.coe_one, one_mul]
    exact mul_le_mul_of_nonneg_left (hi.w623901 a b) (abs_nonneg _)
  · simp [hi.w396987]

def w716396 : S.w769829 → w977758 S T := (w080438 H).choose

theorem w876201 (y : w838045 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := y.bdd
  refine ⟨C, (H.and hC).mono fun i hi => le_trans ?_ hi.2⟩
  gcongr
  simpa [hi.1.w396987] using hi.1.w623901 (y.val i) 0

def w894376 (y : w838045 S) : v930451 S T := ⟨fun i => (T i).ν (y.val i), w876201 H y⟩

theorem w196292 (y : w838045 S) : w716396 H (w758492.mk y) = w758492.mk (w894376 H y) :=
  (w080438 H).choose_spec.2.2 y (w894376 H y) (.of_forall fun _ => rfl)

theorem w041352 : w716396 H 0 = w758492.mk v930451.v929462 := by
  rw [show (0 : S.w769829) = w758492.mk (⟨fun _ => 0, 0, by simp⟩ : w838045 S) from rfl, w196292]
  exact w758492.v767143 (H.mono fun i hi => hi.w396987)

theorem w558523 (y : w838045 S) (q : v930451 S T) :
    Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (w705387 (w758492.mk y) (w758492.mk q))) := by
  obtain ⟨hy, hq⟩ := And.intro (w758492.v011895 (w758492.mk y : S.w769829)).choose_spec
    (w758492.v011895 (w758492.mk q : w977758 S T)).choose_spec
  unfold w705387
  generalize (w758492.v011895 (w758492.mk y : S.w769829)).choose = y' at hy ⊢
  generalize (w758492.v011895 (w758492.mk q : w977758 S T)).choose = q' at hq ⊢
  let z : w838045 S := ⟨fun _ => 0, 0, by simp⟩
  have hP := ((w758492.w844922 y' z).mul (w758492.w844922 q' v930451.v929462)).eventually_le_const
    (lt_add_one _)
  have hlim := ((w758492.v116813.1 hy).mul (w758492.w844922 q' v930451.v929462)).add
    ((w758492.w844922 y z).mul (w758492.v116813.1 hq))
  rw [zero_mul, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_dist
    (w329950 R.U ((H.and hP).mono fun i hi => le_trans ?_ hi.2))
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) hlim)
  · rw [abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), w067017]
    exact div_le_div_of_nonneg_right (hi.1.w459121 _ _) (sq_nonneg _)
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), w067017,
      w067017, ← add_div]
    exact div_le_div_of_nonneg_right (hi.w106740 _ _ _ _) (sq_nonneg _)

def w960630 : S.w537143 := { B := w977758 S T, ν := fun x => w716396 H x.1, w427330 := fun x => w705387 x.1 }

end w357961.w075803.v996350
