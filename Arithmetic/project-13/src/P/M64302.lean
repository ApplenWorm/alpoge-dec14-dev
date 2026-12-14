import P.M25581
import P.M22128
import P.M78089
import P.M50171
import P.M88537
import P.M59837
import P.M73837

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}
namespace w885911
variable {s : Sc} (h : w439130.w181769.w885911 s)
include h
theorem _root_.w439130.w181769.w885911.w900349 : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ h.w885716.le
theorem _root_.w439130.w181769.w885911.w536597 : 0 < (w439130.w181769.v066965 s) ∧ (w439130.w181769.v066965 s) ≤ 1 :=
  ⟨h.w317451 2, h.w841343 (Nat.zero_le 2)⟩
theorem _root_.w439130.w181769.w885911.w433810 : v489123 (w439130.w181769.v066965 s) ≤ (w439130.w181769.v066965 s) := by
  obtain ⟨h₀, h₁⟩ := h.w536597
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end w885911
def _root_.w439130.w181769.v721114 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (w439130.w181769.v594492 s) ^ 2
theorem _root_.w439130.w181769.w023869 (n : ℕ) (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k l, 1 ≤ k →
    w323743 s n C₀ (w136914 (v724479 (s.v115716 n C₀ k) l)) := by
  filter_upwards [w439130.w181769.w742222 n (C₀ := C₀) (by omega),
    w439130.w181769.w026092 n (C₀ := C₀) (by omega)] with s w604799 hb k l hk
  refine w604799 _ _ (le_trans ?_ (w622667 hb hk)) (w256805 (s.w361384 n C₀ k) l)
  simp [Sc.v115716]
theorem _root_.w439130.w181769.w003574 (n : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471,
        ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p}
    (T : v298554 W n s.lam (w439130.w181769.v066965 s)), ∀ j ≤ n, ∀ E, w369767 E → w225675 (T.G j E) ≤ 1 := by
  filter_upwards [w439130.w181769.w803629,
    w439130.w181769.w739528 n 0 0 (w439130.w181769.w293353 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (w603083 _), (T.w804817 j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * v489123 (w439130.w181769.v066965 s) ≤ j * (w439130.w181769.w485201 s) 2 :=
        mul_le_mul_of_nonneg_left hs.w433810 (Nat.cast_nonneg _)
    _ ≤ n * (w439130.w181769.w485201 s) 1 := mul_le_mul hj' (hs.w841343 one_le_two) (hs.w317451 _).le
        (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [w439130.w181769.w485201] using hn
variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w439130.w181769.w118736 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 3 * c + 10 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧
        (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ {q : ℕ} [NeZero q] (W : w131897 → ZMod q) (u : A.M.F) (R D : ℝ),
    w369767 W → w439130.w181769.v721114 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (w439130.w181769.v594492 s) ^ 2 + 1) (D + s.lam ^ C') ∧ w225675 v ≤
        w225675 u + s.lam * (w439130.w181769.v594492 s) / 20 + 2 ∧
      w953472 (s.w109547 1) fun p : w353565 C₀ s.J =>
          dist (A.w420401 p.1 v) (A.w420401 p.1 u ⊞₂ s.w900349 • w851296 (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, w382823, hF⟩ := w439130.w181769.w082794 hA 1 (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w104022, w046396⟩ := w439130.w181769.w508889 hA h₀ (c + 2) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [w439130.w181769.w803629,
    hF,
    w046396,
    w439130.w181769.w687751 1 (C₁ + 1) (w439130.w181769.w056155 (by norm_num))
        (w439130.w181769.v836415 (by intro _ _; omega))] with s hs hF w046396 w513829 q _ W u R D hW hq hu hR hD
  clear w297025 w382823 w104022
  have hH : 400 * H W ≤ (w439130.w181769.v594492 s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, w275113, w094276⟩ := hF W hW.1 (by linarith [w763856 W])
  have w826719 := w275113.smul hA s.w900349
  rw [hs.w900349, ← pow_succ'] at w826719
  have hl := hs.w885716
  have ht := hs.w162176
  obtain ⟨v, w573381, w305471, red⟩ := w046396 u _ _ _ _ _ hu w826719 (hR.trans (hs.v049081 (by omega)))
    (by linarith [hs.w941266, hs.v049081 (show 2 ≤ c + 2 by omega),
          show 0 < s.lam * (w439130.w181769.v594492 s) ^ 2 by positivity])
    (hD.trans (hs.w603497)) (by linarith [hs.w603497])
  refine ⟨v, w573381.mono le_rfl ?_, ?_, red.mono (hs.w685472 (by omega)) fun p hp => ?_⟩
  · linarith [hs.w720961 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have w102697 : w225675 (w851296 A.tow058570 W) ≤ (w439130.w181769.v594492 s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [w761826 hW.1]; linarith) (by positivity) |>.2
    have w340716 : w225675 (s.w900349 • F) ≤ s.lam * ((w439130.w181769.v594492 s) / 20 + s.w109547 1) := by
      rw [w889675, hs.w900349]
      gcongr
      linarith [w572884 F (w851296 A.tow058570 W)]
    linarith [w572884 v (u ⊞₂ s.w900349 • F), w342624 u (s.w900349 • F), hs.w827727 (c + 2),
        hs.w424891]
  · have w418967 : dist (A.w420401 p.1 (s.w900349 • F)) (s.w900349 • w851296 (A.res p.1) W) ≤ 1 := by
      rw [v746865.w817772, w903466.v039638, hs.w900349, ← w405871 p.1 hW.1, ← hs.w424891]
      gcongr
      exact (w586893 p.1 _ _).trans w094276
    have := w933315 (A.w420401 p.1 u) (A.w420401 p.1 (s.w900349 • F)) (A.w420401 p.1 u) (s.w900349 • w851296 (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.w420401 p.1 v) (A.w420401 p.1 u ⊞₂ A.w420401 p.1 (s.w900349 • F))
      (A.w420401 p.1 u ⊞₂ s.w900349 • w851296 (A.res p.1) W), hs.w827727 (c + 2)]
end w357961.w080701.v887503
