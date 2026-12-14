module
public import P.M98400
public import P.M50171
public import P.M34459
public import P.M07574

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.Lift
variable [w439130.w181769.v080436]
open w903466
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
end Shadow
theorem _root_.w439130.w181769.w608626 {s : Sc} (h : 0 ≤ s.lam) : (w938979 (w439130.w181769.v066965 s) s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ (w439130.w181769.v066965 s) := sq_nonneg _
  rw [w938979, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}
theorem _root_.w439130.w181769.w271423 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 6 * c + 27 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset v642603) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (w886509 I) ≤ (w439130.w181769.v594492 s) ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * (w439130.w181769.v594492 s) ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      w225675 w ≤ ∑ v, w225675 (y v) + 2 * s.lam * √(H (w886509 I)) + 8 ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.w420401 p.1 w) (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (w074350 v : ℤ)) yb 6 ⊞₂
          θ • w457746 (A.res p.1) I) ≤ ∑ v, dist (A.w420401 p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, w382823, w042391⟩ := w439130.w181769.w410713 hA h₀ (c + 3) (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w104022, neg⟩ := w439130.w181769.w512204 hA (c + 3) (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₃, w052863, box⟩ := w439130.w181769.w508889 hA h₀ (c + 3) (w439130.w181769.v836415 (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [w042391,
    neg,
    box,
    w439130.w181769.w194841 18 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 1 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 2 m (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w665127 2 1 (c + 1) (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w665127 2 0 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811] with s w042391 neg box hl w344057 hm w513829 w928210 w090949 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear w297025 w382823 w104022 w052863
  have h1 : 1 ≤ s.lam := by linarith
  have w857491 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have w565506 : ∀ a, s.w109547 a ≤ 1 := fun a => by simpa [Sc.w109547] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have w031389 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul w513829 w513829 (by norm_num) (by linarith)]
  obtain ⟨h, rat, w501388, w760635⟩ := w042391 y R D hy (hR.trans (w857491 (by omega))) hD
  obtain ⟨n₀, w308461, w734719⟩ := neg I hI
  have w648002 : IsRat d (θ • n₀) (2 * s.lam * (w439130.w181769.v594492 s) ^ 2) (2 * s.lam ^ m) := by
    refine (w308461.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have w549627 : dist (θ • n₀) (θ • w457746 A.tow058570 I) ≤ 1 := by
    rw [w903466.v039638]
    rw [pow_one] at w928210
    exact le_trans (by gcongr) (w928210.trans (w565506 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨w857491 (by omega), w857491 (by omega), by positivity⟩
  obtain ⟨w, w896664, w577344, w804675⟩ := box h (θ • n₀) _ _ _ _ rat w648002
    (by linarith [step c, w857491 (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, w857491 (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, w896664.mono (by linarith) (by linarith [step m]), ?_, (w760635.v873474 w804675).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have w102457 : w225675 (w457746 A.tow058570 I) = √(H (w886509 I)) := by
      rw [← (w222774 (W := A.tow058570) I).2, Real.sqrt_sq (w603083 _)]
    have w517285 : w225675 (θ • w457746 A.tow058570 I) ≤ 2 * s.lam * √(H (w886509 I)) := by
      rw [w889675, w102457]
      gcongr
    have := w933315 h (θ • n₀) 0 0
    rw [w360789] at this
    unfold w225675 at w501388 w517285 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • w457746 A.tow058570 I) 0, w565506 (c + 3)]
  · rw [pow_zero, mul_one] at w090949
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (w586893 p.1 _ _).trans w549627
    rw [v746865.w817772 p.1 θ (w457746 _ I), w292716] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((w933315 _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [w565506 (c + 3)]
end w357961.w080701.Lift
