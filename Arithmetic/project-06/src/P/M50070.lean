module
public import P.M73837
import P.M78089
public import P.M50171
public import P.M64302
public import P.M15198

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.w439130.w181769.w414779 (a : ℕ) : w439130.w181769.w647204 d n C₀ 0 a 0 := by
  filter_upwards [w439130.w181769.w803629] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.v665726 hA).mono (by linarith [hs.t]) (by simp), w953472.v586705 (hs.w317451 a).le fun p E hE => ?_⟩
  have red : A.w420401 p.1 0 = 0 := w196176.1 ((w194888 p.1 0).2.trans w986523)
  beta_reduce
  rw [red, (𝒮 p).T.w006941 E hE.1, w379801.w272226, dist_self]
  exact (hs.w317451 a).le
include h₀
theorem _root_.w439130.w181769.w474631 {j a c : ℕ} (h : w439130.w181769.w647204 d n C₀ j a c)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ 𝒮 : w439130.w181769.w889322 A n C₀ s,
    ∃ (B : w852595 s n C₀ j) (G : A.M.F), w439130.w181769.v010282 d 𝒮 B G ((w439130.w181769.w485201 s) a) (s.lam ^ c) := by
  filter_upwards [h,
    w439130.w181769.w023869 n h₀] with s h w604799 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (w604799 (ex n j) 0 (w503898 n j)) (w564940 _)
  obtain ⟨I, hI⟩ := w122691 hG.fin
  obtain ⟨l, hl⟩ := w112164 (s.v115716 n C₀ (ex n j + 1)) (insert (v558972 (s.v115716 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := w060629 (s.w361384 n C₀ _) (s.w361384 n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.w439130.w181769.w608760
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → w439130.w181769.w076961 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (w136914 (v724479 (s.v115716 n C₀ k) l)) → w225675 G ≤ 2 := by
  filter_upwards [w439130.w181769.w348425 n h₀,
    w439130.w181769.w003574 n,
    w439130.w181769.w759494 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := w953472.w284972 lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := w572884 (A.w420401 p.1 G) ((𝒮 p).v133105 ((𝒮 p).T.G j E))
  rw [(w194888 p.1 G).2, (w379801.w839020 _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.w439130.w181769.w972466 (k c : ℕ) (hk : 2 ≤ k)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 36 * k + 183 ≤ w439130.w181769.v080436.be) (w161341 : c + 1 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (w226452 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → w439130.w181769.v721114 s q → w439130.w181769.v721114 s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, v050344 (v908891 B.X B.Y) (w226452 p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (w831599 B.X w) ≤ s.w109547 2 ∧
      w225675 w ≤ 3 * w225675 z + s.lam * (w439130.w181769.v594492 s) / 5 + 20 ∧ w953472 (s.w109547 1) fun p =>
        let e := 3 * dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) + 20
        let u := w430135 (w938979 (w439130.w181769.v066965 s) s.lam) B (w226452 p)
        dist (B.g 6 • A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 B.w864864 u)) ≤ e ∧ w225675 (w962033 u) ≤ e ∧ w225675 (w962033 (w831599 B.w864864 u)) ≤ e) := by
  obtain ⟨C₁, w382823, hQ⟩ := w439130.w181769.w552447 (n := n) hA h₀ k (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [w439130.w181769.w803629,
    hQ,
    w439130.w181769.w687751 1 c (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))] with s hs hQ w513829 𝒮 q q' B z R w226452 hq hq' sq sq' hz hR fix
  clear w297025 w161341 w382823
  unfold w439130.w181769.v721114 at sq sq'
  have ht := hs.w162176
  obtain ⟨w, hw, w305471, w254702, red⟩ := hQ 𝒮 B z R _ w226452 hq hq' (by linarith [sq_nonneg (w439130.w181769.v594492 s)]) hz
    (by linarith [hs.v523752 k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, w305471.trans (hs.w685472 hk), w254702.trans ?_, red.mono (hs.w685472 (by omega)) fun _ h => h⟩
  · linarith [hs.w941266, hs.v049081 hk, hs.v523752 k]
  · linarith [hs.w165315 (show c < c + C₁ + 1 by omega), hs.w165315 (show C₁ < c + C₁ + 1 by omega),
      hs.v523752 (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ (w439130.w181769.v594492 s) / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.w885716]
theorem _root_.w439130.w181769.v122109 (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : 3 * a' + 9 ≤ w439130.w181769.v080436.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ w439130.w181769.v080436.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : w852595 s n C₀ j) (G : A.M.F), w439130.w181769.v010282 d 𝒮 B G ((w439130.w181769.w485201 s) a) (s.lam ^ c) →
    ∃ y, w439130.w181769.v750023 d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') ((w439130.w181769.w485201 s) a') ∧ w225675 y ≤ (w439130.w181769.v594492 s) * s.lam)) := by
  obtain ⟨a₁, w382823, hloc⟩ := w439130.w181769.w933233 n h₀ (a' + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c w297025 => ?_⟩
  obtain ⟨C₁, w104022, w046396⟩ := w439130.w181769.w118736 hA h₀ 2 (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w052863, hQ⟩ := w439130.w181769.w972466 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (w439130.w181769.v836415 (by intro _ _; omega)) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [w439130.w181769.w803629,
    hloc,
    w046396,
    hQ,
    w439130.w181769.w329168 n h₀,
    w439130.w181769.w348425 n h₀,
    w439130.w181769.w608760 (A := A) (n := n) h₀,
    w439130.w181769.w687751 1 (c + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w825825 (a₁ + a' + 2) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w639933 1 (a' + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))]
    with s hs hloc w046396 hQ small hat w254702 w513829 one w109547 𝒮 j hj B G hG
  clear w191378 w297025 w382823 w104022 w052863
  set ε := (w439130.w181769.w485201 s) (a₁ + a' + 2)
  have hl := hs.w885716
  have ht := hs.t
  have hlt : 100 * (s.lam * (w439130.w181769.v594492 s)) ≤ s.lam * (w439130.w181769.v594492 s) ^ 2 := by nlinarith [hs.w772309]
  have w239942 : 100 * s.lam ≤ s.lam * (w439130.w181769.v594492 s) := by nlinarith
  have hq := s.w361384 n C₀ (ex n j + 1)
  have w726199 := hG.rat.smul hA s.w900349
  rw [hs.w900349, ← pow_succ'] at w726199
  obtain ⟨z, hz, w298076, w022743⟩ := w046396 B.X _ _ _ (w256805 hq _) (small _ (w222813 n j)) w726199
    (by linarith [hs.w941266]) (by linarith)
  have w147273 := w254702 𝒮 j hj.le _ _ _ G (w503898 n j) (by linarith [hs.w952470 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [w889675, hs.w900349] at w298076
  choose w226452 fix w305471 sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, w194650, w526070, w537904⟩ := hQ 𝒮 B z _ w226452 hq (s.w361384 n C₀ _) (small _ (w222813 n j))
    (small _ ((Nat.le_succ _).trans (w222813 n j)))
    (hz.mono le_rfl (hs.w720961 (by omega) (by omega)))
    (by linarith [hs.w941266, hs.w641148]) fix
  refine ⟨y, ⟨hy, w194650, ((w022743.v873474 hG.lift).v873474 w537904).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.w641148]⟩
  · linarith [hs.w086418 a', hs.w841343 (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.w317451 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.w369714 (w503898 n j) p
  have hz₀ : dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := w305471 p E hE
    rw [← (𝒮 p).w739804, w661912, w379801.w046540, w379801.w460046, w379801.w460046,
      w379801.w740514 _ (w256805 hq _).1, dist_comm] at h₁
    have h₂ := w933315 (A.w420401 p.1 (s.w900349 • G)) (s.w900349 • w851296 (A.res p.1) B.X) (s.w900349 • (𝒮 p).v133105 ((𝒮 p).T.G j E))
      (s.w900349 • w851296 (A.res p.1) B.X)
    rw [dist_self, v746865.w817772, w903466.v039638, hs.w900349, ← v746865.w817772] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.w420401 p.1 z) (A.w420401 p.1 (s.w900349 • G) ⊞₂ s.w900349 • w851296 (A.res p.1) B.X)
      (s.w900349 • (𝒮 p).v133105 ((𝒮 p).T.G j E) ⊞₂ s.w900349 • w851296 (A.res p.1) B.X) ((𝒮 p).v133105 (w226452 p))]
  have w928210 := mul_le_mul_of_nonneg_right (hs.w644248 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have w090949 := mul_le_mul_of_nonneg_right (hs.w644248 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have w962775 := mul_le_mul_of_nonneg_right (hs.w086418 a') hl.le
  have range : w032032 y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, w800729, hrange, w752278⟩ := w378674 (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, w800729.mono (by linarith), hrange, by linarith⟩
end w357961.w080701.v887503
