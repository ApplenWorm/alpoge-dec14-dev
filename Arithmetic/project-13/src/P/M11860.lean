import P.M64945
import P.M10674
import P.M99878
import P.M79233
import P.M78089
import P.M35644

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v234420.w727035.w492574
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v234420

theorem w336629 {L L' : Type*} [w694147 L] [w694147 L'] (f : L →o L') (w573381) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : w560912.w143928 φ) (hc : Continuous φ) (x : w560912 L) :
    w560912.v470658 f w573381 ht (w560912.comp φ h x) = w560912.comp φ h (w560912.v470658 f w573381 ht x) := by
  ext a
  rw [w560912.w040377]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [w560912.w927665.w378893 h _ h1, w560912.w927665.w378893 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [w560912.w927665.w165091 h _ h2,
        w560912.w927665.w165091 h _ h2,
      w560912.w309117 f w573381]
  push_neg at h1 h2
  obtain ⟨w277002, w055743⟩ := h1
  obtain ⟨w747348, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨w277002, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 w055743)⟩
  have w713276 : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨w747348, hb1⟩
  have w005232 : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := w005232.csInf_mem w713276 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [w560912.w927665.w120236 h _ hiff, w560912.w927665.w120236 h _ hiff]
  all_goals exact rfl

theorem w861492 : w372335 := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP w982678 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at w982678
    obtain ⟨hs, hc⟩ := hM P hP w982678.2
    have w745764 := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP w982678.1 _ w745764⟩
    rw [hw P hP _ g w745764.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem w947858 : w508727 := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP w982678 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at w982678
    obtain ⟨⟨hP1, hP2⟩, w169846⟩ := w982678
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · show (A.res P).v481252 g (u ⊞₂ u') = u ⊞₂ u'
      rw [w058570.w648701]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP w169846).2.1
      have w279451 := w357961.w903466.w933315 (A.w420401 P y) (A.w420401 P y') u u'
      have w881442 := dist_triangle (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') (u ⊞₂ u')
      linarith

theorem w512040 : w741567 := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP w982678 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).v481252 g (ξ • u) = ξ • u
    rw [w058570.w527087]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [v746865.w817772, w357961.w903466.v039638]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem w196818 : w767455 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP w982678 E hE
  refine ⟨u, hu, ?_⟩
  have w994276 : dist (A.w420401 P y') (A.w420401 P y) ≤ dist y' y := by
    simpa using (w357961.v746865.w586893 (A := A) P).dist_le_mul y' y
  have w881442 := dist_triangle (A.w420401 P y') (A.w420401 P y) u
  linarith

theorem w973757 : w387867 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP w982678 E hE
  refine ⟨w560912.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := w336629 (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).w610832 g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (w560912.comp φ hφ) (hu g hg))
  · have e1 : A.w420401 P (w560912.comp φ hφ y) = w560912.comp φ hφ (A.w420401 P y) :=
      w336629 (A.red P (ι := Unit)) (A.w884336 P) (A.w058615 P) hφ hL.continuous y
    rw [e1]
    refine ((w560912.w996392 hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end w439130.E.v234420.w727035.w492574
