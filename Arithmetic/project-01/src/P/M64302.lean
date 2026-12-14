module
public import P.M25581
public import P.M22128
import P.M78089
public import P.M50171
public import P.M88537
public import P.M59837
public import P.M73837

@[expose] public section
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
theorem _root_.w439130.w181769.w885911.w687699 (r : ℕ) : ((w439130.w181769.w687699 s) r : ℝ) = (w439130.w181769.v594492 s) ^ r := Real.coe_toNNReal _ (pow_pos h.w162176 r).le
theorem _root_.w439130.w181769.w885911.w536597 : 0 < (w439130.w181769.v066965 s) ∧ (w439130.w181769.v066965 s) ≤ 1 := ⟨h.w317451 2, h.w841343 (Nat.zero_le 2)⟩
theorem _root_.w439130.w181769.w885911.w521046 : (w999028 (w439130.w181769.v066965 s) s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.w536597
  have := h.w885716
  rw [w999028, v579514, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem _root_.w439130.w181769.w885911.w433810 : v489123 (w439130.w181769.v066965 s) ≤ (w439130.w181769.v066965 s) := by
  obtain ⟨h₀, h₁⟩ := h.w536597
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end w885911
def _root_.w439130.w181769.v721114 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (w439130.w181769.v594492 s) ^ 2
theorem _root_.w439130.w181769.w329168 (n : ℕ) (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k ≤ 2 * n + 51, w439130.w181769.v721114 s (s.v115716 n C₀ k) :=
  w439130.w181769.w937791 n (C₀ := C₀) (by omega) _ le_rfl
theorem _root_.w439130.w181769.w023869 (n : ℕ) (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k l, 1 ≤ k →
    w323743 s n C₀ (w136914 (v724479 (s.v115716 n C₀ k) l)) := by
  filter_upwards [w439130.w181769.w742222 n (C₀ := C₀) (by omega),
    w439130.w181769.w026092 n (C₀ := C₀) (by omega)] with s w604799 hb k l hk
  refine w604799 _ _ (le_trans ?_ (w622667 hb hk)) (w256805 (s.w361384 n C₀ k) l)
  simp [Sc.v115716]
theorem _root_.w439130.w181769.w348425 (n : ℕ) (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k l, 1 ≤ k → ∀ p : w353565 C₀ s.J,
    ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w648824 s E (w136914 (v724479 (s.v115716 n C₀ k) l)) := by
  filter_upwards [w439130.w181769.w023869 n h₀,
    w439130.w181769.w600892] with s w604799 hat k l hk using hat (w604799 k l hk)
theorem _root_.w439130.w181769.w003574 (n : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p}
    (T : v298554 W n s.lam (w439130.w181769.v066965 s)), ∀ j ≤ n, ∀ E, w369767 E → w225675 (T.G j E) ≤ 1 := by
  filter_upwards [w439130.w181769.w803629,
    w439130.w181769.w739528 n 0 0 (w439130.w181769.w293353 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (w603083 _), (T.w804817 j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * v489123 (w439130.w181769.v066965 s) ≤ j * (w439130.w181769.w485201 s) 2 := mul_le_mul_of_nonneg_left hs.w433810 (Nat.cast_nonneg _)
    _ ≤ n * (w439130.w181769.w485201 s) 1 := mul_le_mul hj' (hs.w841343 one_le_two) (hs.w317451 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [w439130.w181769.w485201] using hn
section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]
variable [MulAction w328301 X] [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]
end Cone
variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w439130.w181769.w118736 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 3 * c + 10 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ {q : ℕ} [NeZero q] (W : w131897 → ZMod q) (u : A.M.F) (R D : ℝ),
    w369767 W → w439130.w181769.v721114 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (w439130.w181769.v594492 s) ^ 2 + 1) (D + s.lam ^ C') ∧ w225675 v ≤ w225675 u + s.lam * (w439130.w181769.v594492 s) / 20 + 2 ∧
      w953472 (s.w109547 1) fun p : w353565 C₀ s.J => dist (A.w420401 p.1 v) (A.w420401 p.1 u ⊞₂ s.w900349 • w851296 (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, w382823, hF⟩ := w439130.w181769.w082794 hA 1 (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w104022, w046396⟩ := w439130.w181769.w508889 hA h₀ (c + 2) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [w439130.w181769.w803629,
    hF,
    w046396,
    w439130.w181769.w687751 1 (C₁ + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))] with s hs hF w046396 w513829 q _ W u R D hW hq hu hR hD
  clear w297025 w382823 w104022
  have hH : 400 * H W ≤ (w439130.w181769.v594492 s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, w275113, w094276⟩ := hF W hW.1 (by linarith [w763856 W])
  have w826719 := w275113.smul hA s.w900349
  rw [hs.w900349, ← pow_succ'] at w826719
  have hl := hs.w885716
  have ht := hs.w162176
  obtain ⟨v, w573381, w305471, red⟩ := w046396 u _ _ _ _ _ hu w826719 (hR.trans (hs.v049081 (by omega)))
    (by linarith [hs.w941266, hs.v049081 (show 2 ≤ c + 2 by omega), show 0 < s.lam * (w439130.w181769.v594492 s) ^ 2 by positivity])
    (hD.trans (hs.w603497)) (by linarith [hs.w603497])
  refine ⟨v, w573381.mono le_rfl ?_, ?_, red.mono (hs.w685472 (by omega)) fun p hp => ?_⟩
  · linarith [hs.w720961 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have w102697 : w225675 (w851296 A.tow058570 W) ≤ (w439130.w181769.v594492 s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [w761826 hW.1]; linarith) (by positivity) |>.2
    have w340716 : w225675 (s.w900349 • F) ≤ s.lam * ((w439130.w181769.v594492 s) / 20 + s.w109547 1) := by
      rw [w889675, hs.w900349]
      gcongr
      linarith [w572884 F (w851296 A.tow058570 W)]
    linarith [w572884 v (u ⊞₂ s.w900349 • F), w342624 u (s.w900349 • F), hs.w827727 (c + 2), hs.w424891]
  · have w418967 : dist (A.w420401 p.1 (s.w900349 • F)) (s.w900349 • w851296 (A.res p.1) W) ≤ 1 := by
      rw [v746865.w817772, w903466.v039638, hs.w900349, ← w405871 p.1 hW.1, ← hs.w424891]
      gcongr
      exact (w586893 p.1 _ _).trans w094276
    have := w933315 (A.w420401 p.1 u) (A.w420401 p.1 (s.w900349 • F)) (A.w420401 p.1 u) (s.w900349 • w851296 (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.w420401 p.1 v) (A.w420401 p.1 u ⊞₂ A.w420401 p.1 (s.w900349 • F))
      (A.w420401 p.1 u ⊞₂ s.w900349 • w851296 (A.res p.1) W), hs.w827727 (c + 2)]
theorem _root_.w439130.w181769.w819135 (r k c : ℕ) (hk : 1 ≤ k)
    [w439130.w181769.w488775 (C : ℝ)] (w191378 : r + 1 ≤ w439130.w181769.v080436.al) (w297025 : 30 * k + 79 ≤ w439130.w181769.v080436.be) (w161341 : c + 3 * k + 17 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) {Γ : Type} (Z : w131897 → Γ)
    {q : ℕ} [NeZero q] (W : w131897 → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → w369767 W → w439130.w181769.v721114 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ w953472 (2 * s.w109547 1) fun p =>
      dist (A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 Z ((w439130.w181769.w687699 s) r • yo p ⊞₂ s.w900349 • w851296 (𝒮 p).W W))) ≤
        (w439130.w181769.v594492 s) ^ r * dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo p)) + 3) := by
  obtain ⟨C₁, w382823, w046396⟩ := w439130.w181769.w118736 hA h₀ (k + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w104022, w424751⟩ := w439130.w181769.w625418 (n := n) hA h₀ (k + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [w439130.w181769.w803629,
    w046396,
    w424751,
    w439130.w181769.w861565 4 r (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 1 (c + C₁ + 2) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))]
    with s hs w046396 w424751 hr w513829 𝒮 Γ Z q _ W y yo w512847 hW hq hy
  clear w191378 w297025 w161341 w382823 w104022
  have w046161 := hy.smul hA ((w439130.w181769.w687699 s) r)
  rw [hs.w687699] at w046161
  have weight : ∀ m, 4 * ((w439130.w181769.v594492 s) ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.w885716 m).le
  have hrange : (w439130.w181769.v594492 s) ^ r * s.lam ^ k + s.lam * (w439130.w181769.v594492 s) ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.w941266, hs.v049081 (show 2 ≤ k + 1 by omega), hs.w165315 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have w774704 : (w439130.w181769.v594492 s) ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.v049081 (show c + 1 ≤ c + C₁ + 1 by omega), hs.w165315 (show C₁ < c + C₁ + 1 by omega),
      hs.v523752 (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.v049081 (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * (w439130.w181769.v594492 s) ^ 2 := mul_pos hs.w885716 (pow_pos hs.w162176 2)
  obtain ⟨v, w573381, -, w479051⟩ := w046396 W _ _ _ hW hq w046161 (by linarith) (by linarith [hs.v523752 C₁])
  obtain ⟨w, hw, -, w250497⟩ := w424751 𝒮 Z v _ _ (fun p => (w439130.w181769.w687699 s) r • yo p ⊞₂ s.w900349 • w851296 (𝒮 p).W W) w512847 w573381 (by linarith)
    (by linarith [hs.w643295])
  refine ⟨w, hw.mono hrange ?_, (w479051.v873474 w250497).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left w774704 _).trans (hs.w720961 (by omega) (by omega))
  · linarith [hs.w685472 (show 1 ≤ k + 1 by omega)]
  · have := w933315 (A.w420401 p.1 ((w439130.w181769.w687699 s) r • y)) (s.w900349 • w851296 (A.res p.1) W) ((w439130.w181769.w687699 s) r • (𝒮 p).v133105 (yo p))
      (s.w900349 • w851296 (A.res p.1) W)
    rw [dist_self, v746865.w817772, w903466.v039638, hs.w687699, ← v746865.w817772] at this
    have w059894 : (𝒮 p).v133105 ((w439130.w181769.w687699 s) r • yo p ⊞₂ s.w900349 • w851296 (𝒮 p).W W) =
        (w439130.w181769.w687699 s) r • (𝒮 p).v133105 (yo p) ⊞₂ s.w900349 • w851296 (A.res p.1) W := by
      rw [w379801.w046540, w379801.w460046, w379801.w460046, w379801.w740514 _ hW.1]
    have h₂ := hp.2
    rw [w059894] at h₂
    linarith [hp.1, hs.w827727 (k + 1), dist_triangle (A.w420401 p.1 v)
      (A.w420401 p.1 ((w439130.w181769.w687699 s) r • y) ⊞₂ s.w900349 • w851296 (A.res p.1) W) ((w439130.w181769.w687699 s) r • (𝒮 p).v133105 (yo p) ⊞₂ s.w900349 • w851296 (A.res p.1) W)]
end w357961.w080701.v887503
