module
public import P.M78143
public import P.M07549
public import P.M88393
import P.M40697
public import P.M50171
public import P.M71392
public import P.M53888
public import P.M50577
public import P.M14570

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
variable [w439130.w181769.v080436]
open w903466
section w648824
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end w648824
theorem _root_.w439130.w181769.w094080 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.v115716 n C₀ (k + 1)) (s.v115716 n C₀ k), ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w648824 s E (w136914 B.Y) ∧
      Indep B.X (v908891 B.Y E) ∧ (∀ v, w205776 (B.g v) E = E) ∧ ∀ v ≤ s.w253057 C₀ + 1,
      v780494 (fun ω => v163401 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ v163401 p.1 n (v156606 B.X (fun ω => v * w136914 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [w439130.w181769.w742222 n (C₀ := C₀) (by omega),
    w439130.w181769.w600892,
    w439130.w181769.w457071 n h₀,
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num))] with s w104601 hat wrap w513829 p k hk B
  obtain ⟨hX, hY, hi⟩ := w250976.1 (B.w405995 (s.w361384 _ _ _) (s.w361384 _ _ _))
  obtain ⟨E₀, w636585⟩ := hat (w104601 _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, w680519, w269027⟩ := w409855 B w636585
  refine ⟨E, hE, w680519, w269027, fun v w573381 => (w462708 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.w253057 C₀ + 1 : ℕ) * (s.v115716 n C₀ k : ℝ)) / s.v115716 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem _root_.w439130.w181769.w687746 (n C₀ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam (w439130.w181769.v066965 s)), ∀ j < n, ∀ L L', w369767 L → w369767 L' → v780494 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [w439130.w181769.w213420 2 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w336786 n C₀,
    w439130.w181769.w123383,
    w439130.w181769.w194841 8 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num))] with s w176568 log ⟨_, hi⟩ hl w513829 p W _
    T j hj L L' hL hL' h
  have w755921 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have w305471 := w670055 (T.w146884 j hj).eqv (v171196.1 (T.w213170 j hj)) hL hL' h w755921
  have w353121 := w176568 _ _ (by positivity) le_rfl (log p)
  have small : s.w109547 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at w305471
  refine w305471.trans (le_trans ?_ (w353121.trans small))
  gcongr
  nlinarith
theorem _root_.w439130.w181769.w751384 (n C₀ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam (w439130.w181769.v066965 s)), ∀ j < n, ∀ a : ℝ≥0, s.lam * (w439130.w181769.v594492 s) ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, w369767 (v908891 E₁ E₂) →
    dist (w389865 T j E₁ E₂ c) ((w389865 T j E₁ E₂ c).v311397 a) ≤ s.w109547 17 := by
  filter_upwards [w439130.w181769.w067572 17 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w123383,
    w439130.w181769.w580555,
    w439130.w181769.w028810 (1600 * (n + 1)) (w439130.w181769.w454768 n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := w926828 hE c
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hL
  have hG : w225675 (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.w804817 j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : w225675 (w389865 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (w603083 _) (by linarith)
    linarith [w342624 (T.q j (v642264 E₁ E₂ c)) (w999028 (w439130.w181769.v066965 s) s.lam • T.G j E₂), w889675 (w999028 (w439130.w181769.v066965 s) s.lam) (T.G j E₂),
      T.w215372 j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √(w439130.w181769.v594492 s) := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.w371964 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √(w439130.w181769.v594492 s) * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√(w439130.w181769.v594492 s) * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√(w439130.w181769.v594492 s) * √(w439130.w181769.v594492 s)) := by gcongr; linarith
    _ = s.lam * (w439130.w181769.v594492 s) := by rw [Real.mul_self_sqrt (by linarith)]
theorem _root_.w439130.w181769.w885340 : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ {L : Type} [w694147 L] (x : w560912 L) (a : ℝ≥0), w523772 x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * (w439130.w181769.v594492 s) * w225675 x ^ 2 ≤ a ^ 2 → w999028 (w439130.w181769.v066965 s) s.lam * dist x (x.v311397 a) ≤ s.w109547 17 := by
  filter_upwards [w439130.w181769.w067572 19 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w665127 2 1 17 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w123383,
    w439130.w181769.w580555] with s clip w109547 ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have w305471 := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi w305471 dist_nonneg (by linarith)).trans (by simpa using w109547)
end w357961.w080701.w565168
