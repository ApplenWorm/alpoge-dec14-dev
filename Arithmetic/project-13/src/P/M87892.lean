import P.M44110
import P.M10674

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w625698
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

theorem w371527 (hT : v518328) : w625698 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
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
    have t := (hc P hP w169846).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have w279451 := w357961.w903466.w933315 (A.w420401 P y) (A.w420401 P y') (w P E) (w' P E)
    have w881442 := dist_triangle (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') (w P E ⊞₂ w' P E)
    linarith

theorem w006202 (hT : v518328) : w433112 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, w982678⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra w713276
    push_neg at w713276
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => w713276 P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at w982678
  obtain ⟨⟨⟨hP1, hP2⟩, w169846⟩, w368823⟩ := w982678
  obtain ⟨E, hE⟩ := hf P hP w169846
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP w368823).2.2.1
  have w994276 : dist (A.w420401 P y) (A.w420401 P y') ≤ dist y y' := by
    simpa using (w357961.v746865.w586893 (A := A) P).dist_le_mul y y'
  have w112052 : 0 ≤ S.v159054 := Real.sqrt_nonneg _
  have w697829 := dist_triangle4 (w P E) (A.w420401 P y) (A.w420401 P y') (w' P E)
  have w680346 := dist_triangle4 (A.w420401 P y) (w P E) (w' P E) (A.w420401 P y')
  rw [dist_comm (w P E) (A.w420401 P y)] at w697829
  rw [dist_comm (w' P E) (A.w420401 P y')] at w680346
  rw [abs_le]
  constructor <;> linarith

theorem w995135 : w116289 := fun _ _ hT => w371527 hT

theorem w073140 : w508412 := fun _ _ hT => w006202 hT

end w439130.E.v208099.w727035.w625698
