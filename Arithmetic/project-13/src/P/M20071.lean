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

theorem w396987 : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.w791263, w560912.w598705, w903466.w986523])

theorem w384365 (p : T.P) : T.b 0 p = 0 := by simpa using h.w110835 0 0 p

theorem w106740 (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.w200129 y y' p T.o
  have h₂ := h.w200129 y' y p T.o
  have h₃ := h.w200129 y' 0 p q
  have h₄ := h.w200129 y' 0 q p
  simp only [h.w462505, h.w384365] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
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
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).w437800 (g i), dist_smul]
def v930451.v481252 (g : w675311) (p : v930451 S T) : v930451 S T := ⟨fun i => g i • p.val i, p.w511011 g⟩
def v930451.v929462 : v930451 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem w423905 (g : w675311) : ∃ F : w977758 S T → w977758 S T, ∀ p : v930451 S T, F (w758492.mk p) = w758492.mk (p.v481252 g) :=
  (w758492.w364122 (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (v930451.v929462.w511011 g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def w677758 (g : w675311) : w977758 S T → w977758 S T := (w423905 g).choose
theorem w013954 (g : w675311) (p : v930451 S T) : w677758 g (w758492.mk p) = w758492.mk (p.v481252 g) := (w423905 g).choose_spec p
theorem w699933 (p : w977758 S T) : w677758 1 p = p := by
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  exact (w013954 1 p).trans (w758492.v767143 (.of_forall fun i => one_smul _ (p.val i)))
theorem w793830 (g h : w675311) (p : w977758 S T) : w677758 (g * h) p = w677758 g (w677758 h p) := by
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  rw [w013954, w013954, w013954]
  exact w758492.v767143 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem w677639 (g : w675311) : Isometry (w677758 g : w977758 S T → w977758 S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := w758492.v011895 p
  obtain ⟨q, rfl⟩ := w758492.v011895 q
  rw [w013954, w013954, w758492.v577448, w758492.v577448]
  simp only [v930451.v481252, dist_smul]
instance : MulAction w675311 (w977758 S T) where
  smul := w677758
  one_smul := w699933
  mul_smul := w793830
instance : IsIsometricSMul w675311 (w977758 S T) := ⟨w677639⟩
theorem v691370 (g : w675311) (p : v930451 S T) : g • w758492.mk p = w758492.mk (p.v481252 g) := w013954 g p

def w705387 (x : S.w769829) (p : w977758 S T) : ℝ := w973788 R.U fun i =>
  (T i).b ((w758492.v011895 x).choose.val i) ((w758492.v011895 p).choose.val i) / (S.lam i : ℝ) ^ 2

private theorem w740015 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [w226807, w226807, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).v602443)
include H

theorem w080438 : ∃ F : S.w769829 → w977758 S T, LipschitzWith 1 F ∧
    (∀ y : w838045 S, ∃ p : v930451 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : w838045 S) (p : v930451 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (w758492.mk y) = w758492.mk p :=
  w758492.w593112 (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.w623901 a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.w396987, dist_self, mul_zero]⟩
def w716396 : S.w769829 → w977758 S T := (w080438 H).choose
theorem w876201 (y : w838045 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (w080438 H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def w894376 (y : w838045 S) : v930451 S T := ⟨fun i => (T i).ν (y.val i), w876201 H y⟩
theorem w196292 (y : w838045 S) : w716396 H (w758492.mk y) = w758492.mk (w894376 H y) :=
  (w080438 H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem w041352 : w716396 H 0 = w758492.mk v930451.v929462 :=
  (w080438 H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.w396987.symm)

theorem w558523 (y : w838045 S) (q : v930451 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (w705387 (w758492.mk y) (w758492.mk q))) := by
  set y' := (w758492.v011895 (w758492.mk y)).choose
  set q' := (w758492.v011895 (w758492.mk q)).choose
  have w445233 : w758492.mk y' = w758492.mk y := (w758492.v011895 (w758492.mk y)).choose_spec
  have eq : w758492.mk q' = w758492.mk q := (w758492.v011895 (w758492.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (w705387 (w758492.mk y) (w758492.mk q))) := by
    refine w329950 R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (w740015 i (hi.w459121 _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((w758492.v116813.1 w445233).mul (w758492.w844922 q' v930451.v929462)).add
    ((w758492.w795797 y).mul (w758492.v116813.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.w106740 _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (w740015 i le_rfl) (w740015 i le_rfl)

def w960630 : S.w537143 := { B := w977758 S T, ν := fun x => w716396 H x.1, w427330 := fun x => w705387 x.1 }

end w357961.w075803.v996350
