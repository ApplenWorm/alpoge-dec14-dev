import P.M38825
import P.M10674
import P.M99878
import P.M79233
import P.M78089
import P.M35644
import P.M81101

open scoped NNReal BigOperators
noncomputable section
namespace w403962.v288354
open w357961 w357961.w075803 w903466

private theorem w336629 {L L' : Type*} [w694147 L] [w694147 L'] (f : L →o L') (w573381) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : w560912.w143928 φ) (hc : Continuous φ) (x : w560912 L) :
    w560912.v470658 f w573381 ht (w560912.comp φ h x) = w560912.comp φ h (w560912.v470658 f w573381 ht x) := by
  ext a
  rw [w560912.w040377]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [w560912.w927665.w378893 h _ h1, w560912.w927665.w378893 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [w560912.w927665.w165091 h _ h2,
      w560912.w927665.w165091 h _ h2, w560912.w309117 f w573381]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [w560912.w927665.w120236 h _ hiff, w560912.w927665.w120236 h _ hiff]
  rfl

theorem w989245 (hV : w986935) : w708055 := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP w982678 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at w982678
  obtain ⟨hs, hc⟩ := hM P hP w982678.2
  have w745764 := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP w982678.1 _ w745764⟩
  rw [hw P hP _ g w745764.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem w181345 (hR : w982958.w357733) : w580611 := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP w982678 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.w068945 := by gcongr
  simp only [Finset.mem_union, not_or] at w982678
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := w982678
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).v481252 g (u ⊞₂ u') = u ⊞₂ u'
    rw [w058570.w648701]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have w279451 := w357961.w903466.w933315 (A.w420401 P y) (A.w420401 P y') u u'
    have w881442 := dist_triangle (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') (u ⊞₂ u')
    linarith

theorem w472544 : w457864 := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP w982678 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).v481252 g (ξ • u) = ξ • u
    rw [w058570.w527087]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [v746865.w817772, w357961.w903466.v039638]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg

theorem w927171 : w219191 := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP w982678 E hE
  refine ⟨u, hu, ?_⟩
  have w994276 : dist (A.w420401 P y') (A.w420401 P y) ≤ dist y' y := by
    simpa using (w357961.v746865.w586893 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.w420401 P y') (A.w420401 P y) u]

theorem w532630 : w251320 := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP w982678 E hE
  refine ⟨w560912.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (w336629 ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).w610832 g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (w560912.comp φ hφ) (hu g hg))
  · have w418967 : A.w420401 P (w560912.comp φ hφ y) = w560912.comp φ hφ (A.w420401 P y) :=
      w336629 (A.red P (ι := Unit)) (A.w884336 P) (A.w058615 P) hφ hL.continuous y
    rw [w418967]
    simpa using ((w560912.w996392 hφ hL).dist_le_mul _ _).trans (by simpa using hd)

end w403962.v288354
