module

public import P.M87742
public import P.M52477
public import P.M69489
public import P.M13972
public import P.M61578
public import P.M46143
public import P.M07387
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w113671

theorem w200129 {E : w541013 L} (y : E.w.W.M.F) {n n' : E.S.X} (hn : E.S.w907786 n = 0) (hn' : E.S.w907786 n' = 0) :
    |E.S.b y n - E.S.b y n'| ≤ w225675 y * dist n n' := by
  have hz : ((0 : ℝ≥0) • y) = 0 := by
    have h := w889675 (0 : ℝ≥0) y
    rw [NNReal.coe_zero, zero_mul] at h
    have h' : dist ((0 : ℝ≥0) • y) 0 = 0 := h
    exact dist_eq_zero.1 h'
  have hb : ∀ m : E.S.X, E.S.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have h := E.S.v485645.w110835 (0 : ℝ≥0) 0 y m
    rw [w560912.w352774, NNReal.coe_zero, zero_mul] at h
    exact h
  have h := (E.S.v485645.w453492 y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  have h2 : dist y.w219048 ((0 : ℝ≥0) • y).w219048 ≤ w225675 y := by
    refine (w560912.w473092 E.S.v485645.w136977 _ _).trans (le_of_eq ?_)
    rw [hz]; rfl
  calc |E.S.b y n - E.S.b y n'|
        = |(E.S.b y n - E.S.b ((0 : ℝ≥0) • y) n) - (E.S.b y n' - E.S.b ((0 : ℝ≥0) • y) n')| := by
          rw [hb n, hb n', sub_zero, sub_zero]
    _ ≤ dist y.w219048 ((0 : ℝ≥0) • y).w219048 * dist n n' := h
    _ ≤ w225675 y * dist n n' := mul_le_mul_of_nonneg_right h2 dist_nonneg

theorem w257955 {E : w541013 L} (w : E.w.W.M.F) : w225675 w.w219048 ≤ w225675 w := by
  have h2 := w560912.w643623 (by rw [w322504.w948958]; exact E.w.W.mass) w
  have h3 := w603083 w.w219048
  have h4 := w603083 w
  nlinarith [sq_nonneg w.v463997]

theorem v171493 {Z : ℝ} (w512847 : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : (Z ^ b)⁻¹ ≤ (Z ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ w512847 h)

theorem w986281 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

open w958371 in
theorem w785591 (hH : v690086.w416668 L) : ∀ κ K : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (F.M : ℝ) ≤ E.Z ^ κ → dist F.w199037 F.x' ≤ E.g.β * (E.Z ^ K)⁻¹ ∧ E.S.w907786 F.w199037 = 0 := by
  intro κ K
  obtain ⟨w383179, h5⟩ := w851419 hH κ (2 * K + 3)
  obtain ⟨w550517, w911673⟩ := w598261 hH (κ + 2) (2 * K + 3)
  obtain ⟨w548892, h7⟩ := w012767 hH κ (2 * K + 3)
  obtain ⟨w421463, w376869⟩ := w383319 hH κ (2 * K + 3)
  obtain ⟨w858088, w004267⟩ := w264789.w221204 (L := L)
  obtain ⟨w564439, w754179⟩ := w776504 (L := L)
  obtain ⟨w670335, w206190⟩ := w696611 (L := L) κ
  refine ⟨w383179 + w550517 + w548892 + w421463 + w858088 + w564439 + w670335, fun E hE F w320062 => ?_⟩
  have hO : ∀ c', c' ≤ w383179 + w550517 + w548892 + w421463 + w858088 + w564439 + w670335 → E.v364617 c' := fun c' h => hE.mono h
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w253622 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := w253622.ne'
  have w806963 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos w253622 n
  have hβ : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ w253622).le
  have w844882 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.w392930
  have w750830 : (F.M : ℝ) ≤ E.Z ^ (κ + 2) := w320062.trans (pow_le_pow_right₀ w081952 (by omega))
  obtain ⟨hX, hXs, -⟩ := (w250976 (E := F.X) (E' := fun ω k => F.w220291 k ω)).1 F.w405995
  obtain ⟨w123109, -⟩ := (w834876 (E := F.w220291)).1 hXs
  obtain ⟨-, -, w774360, w518887, w249014⟩ := w004267 E (hO w858088 (by omega)) F
  have w125360 : w225675 (E.ℛ.w293067 F.w456816 F.q F.X) ≤ E.Z :=
    w986281 (w603083 _) w253622.le (w754179 E (hO w564439 (by omega)) F.m F.q F.w456816 F.X w774360 hX)
  have w929205 : F.v990159 ^ 2 ≤ E.Z ^ 2 := w754179 E (hO w564439 (by omega)) F.m F.q F.c F.X w249014 hX
  have hsS : w225675 (w381257 Finset.univ fun j => E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) ≤ E.Z ^ (κ + 1) :=
    w206190 E (hO w670335 (by omega)) (ν := Fin F.M) F.m (fun _ => F.s) (fun _ => F.q₁) F.w220291
      (by simpa using w320062) (fun _ => w518887) w123109
  have hδ : 0 < (E.Z ^ (2 * K + 3))⁻¹ := inv_pos.2 (w806963 _)
  have hδ1 : (E.Z ^ (2 * K + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w081952)
  have hρ : F.w136254 ≤ F.v990159 ^ 2 := by
    have h0 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    show F.v990159 ^ 2 * (1 - (F.M : ℝ)⁻¹) ≤ F.v990159 ^ 2
    nlinarith [mul_nonneg (sq_nonneg F.v990159) h0]
  have w337930 : ∀ j, dist (F.w292559 j) F.w145145 ^ 2 ≤ F.w136254 + (E.Z ^ (2 * K + 3))⁻¹ :=
    fun j => h7 E (hO w548892 (by omega)) F w320062 j
  have hc : ∀ j, dist (F.w292559 j) F.w145145 ≤ Real.sqrt (F.w136254 + (E.Z ^ (2 * K + 3))⁻¹) :=
    fun j => (le_abs_self _).trans (Real.abs_le_sqrt (w337930 j))
  have w205478 : w225675 F.w145145 ^ 2 ≤ F.v990159 ^ 2 / F.M + (E.Z ^ (2 * K + 3))⁻¹ := w376869 E (hO w421463 (by omega)) F w320062
  have w206824 : F.v990159 ^ 2 / F.M ≤ E.Z ^ 2 := (div_le_self (sq_nonneg _) w844882).trans w929205
  have w126875 : w225675 F.w145145 ≤ E.Z + 1 := w986281 (w603083 _) (by linarith) (by nlinarith)
  have w392746 : ∀ j, dist (F.w292559 j) F.w145145 ≤ E.Z + 1 := fun j =>
    w986281 dist_nonneg (by linarith) (by nlinarith [w337930 j])
  have hxo : ∀ j, dist (F.w890725 j) v887503.o ≤ E.A * E.Z ^ (κ + 2) := fun j => by
    have hb1 : w225675 (F.p ⊞₂ F.w292559 j) ≤ w225675 F.p + w225675 (F.w292559 j) := by
      have h := w933315 F.p (F.w292559 j) 0 0
      rw [w360789] at h
      exact h
    have hp : w225675 F.p ≤ w225675 (E.ℛ.w293067 F.w456816 F.q F.X) + w225675 (w381257 Finset.univ fun j => E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) := by
      have h := w933315 (E.ℛ.w293067 F.w456816 F.q F.X) (w381257 Finset.univ fun j => E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) 0 0
      rw [w360789] at h
      exact h
    have w960916 : w225675 (F.w292559 j) ≤ dist (F.w292559 j) F.w145145 + w225675 F.w145145 := dist_triangle _ _ _
    have w462571 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ w081952 (by omega)
    have hpow2 : E.Z ^ (κ + 2) = E.Z * E.Z ^ (κ + 1) := by ring
    have hw : w225675 (F.p ⊞₂ F.w292559 j) ≤ E.Z ^ (κ + 2) := by
      rw [hpow2]
      nlinarith [w392746 j, mul_le_mul_of_nonneg_right w512847 (w806963 (κ + 1)).le]
    calc dist (F.w890725 j) v887503.o = w225675 (E.A • (F.p ⊞₂ F.w292559 j)).w219048 :=
          E.S.v485645.w128974 (E.A • (F.p ⊞₂ F.w292559 j))
      _ = E.A * w225675 (F.p ⊞₂ F.w292559 j).w219048 := by rw [w560912.w500733, w889675]
      _ ≤ E.A * w225675 (F.p ⊞₂ F.w292559 j) := mul_le_mul_of_nonneg_left (w257955 _) E.A.2
      _ ≤ E.A * E.Z ^ (κ + 2) := mul_le_mul_of_nonneg_left hw E.A.2
  haveI : Nonempty E.S.v485645.T.tow738040.X := ⟨E.S.v885041 0⟩
  have hR : 0 ≤ (E.A : ℝ) * E.Z ^ (κ + 2) := mul_nonneg E.A.2 (w806963 _).le
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.w392930⟩, Finset.mem_univ _⟩
  have hxK : ∀ j, F.w890725 j ∈ {n ∈ E.S.v485645.B | E.S.v485645.w907786 n = 0} ∩
      Metric.closedBall v887503.o ((E.A : ℝ) * E.Z ^ (κ + 2)) :=
    fun j => ⟨⟨E.S.v485645.w870149 _, w414613 _⟩, Metric.mem_closedBall.2 (hxo j)⟩
  have hKc := E.S.v485645.w456682.v003453 (v349236.w443555.w238791 v887503.o hR)
    ⟨F.w890725 ⟨0, F.w392930⟩, hxK _⟩
  have w640775 := v349236.w443555.w872789 hKc hs (fun j _ => hxK j)
  have w910512 : E.S.w907786 F.w199037 = 0 := w640775.1.2
  have w683831 : dist F.w199037 v887503.o ≤ E.A * E.Z ^ (κ + 2) := Metric.mem_closedBall.1 w640775.2
  have w535042 := w911673 E (hO w550517 (by omega)) F w750830 F.w199037 w910512 w683831
  have w850081 : ∑ j, (E.S.b (F.w292559 j) F.w199037 - E.S.b F.w145145 F.w199037) ≤
      (F.M : ℝ) * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, F.w699561 F.w199037,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have w459030 : 0 ≤ E.g.β * (E.Z ^ (2 * K + 3))⁻¹ := (mul_pos hβ hδ).le
    nlinarith [mul_le_mul_of_nonneg_right w844882 w459030]
  have w916578 : ∀ j, (E.A : ℝ) * F.w136254 - E.g.β * (E.Z ^ (2 * K + 3))⁻¹ ≤
      E.S.b (F.w292559 j) (F.w890725 j) - E.S.b F.w145145 (F.w890725 j) := fun j => h5 E (hO w383179 (by omega)) F w320062 j
  have w750152 := F.w168972 hδ (mul_pos hβ hδ).le hc w850081 w916578
  have hW : (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 = ((E.Z ^ K)⁻¹) ^ 2 := by
    rw [show 2 * K + 3 = K * 2 + 3 by ring, pow_add, pow_mul]
    field_simp
  have w724196 : 3 * E.Z ^ 2 + 4 * E.Z ≤ E.Z ^ 3 := by nlinarith
  refine ⟨w986281 dist_nonneg (mul_pos hβ (inv_pos.2 (w806963 K))).le (w750152.trans ?_), w910512⟩
  calc 3 * (E.A : ℝ) ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ + 4 * E.A * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹)
        = E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * (3 * E.Z ^ 2 + 4 * E.Z) := by rw [hA]; ring
    _ ≤ E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left w724196 (mul_nonneg (sq_nonneg _) hδ.le)
    _ = (E.g.β * (E.Z ^ K)⁻¹) ^ 2 := by rw [mul_assoc, hW]; ring

end w113671

end w920300.w541013

end
