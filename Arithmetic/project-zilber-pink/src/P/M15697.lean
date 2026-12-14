module
public import P.M67883
public import P.M89979
public import P.M83622
public import P.M27458
public import P.M52572
public import P.M94758
public import P.M40296

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w431584 (hH : w416668 L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ w753192 : ℕ, c₂ ≤ w753192 ∧ ∀ cF : ℕ, w753192 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ sc₂ : w816080, w960510 w sc sc₂ g c₂ cF →
      Nonempty (w467815 w c sc sc₂ g σ iA w563421 S q J X V Ps) := by
  obtain ⟨cH, w702812, w701769⟩ := w569795 hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨w175595, w277847⟩ := w701769 cF hcF
  obtain ⟨cS, w234599⟩ := w057328.w287692 (L := L)
  obtain ⟨w809109, w916902⟩ := w057328.w337163 (L := L) cH c₂ cF
  obtain ⟨w929975, w970366⟩ := w057328.w840462 (L := L) cH c₂
  obtain ⟨w591178, w772902⟩ := w057328.w891236 (L := L)
  refine ⟨max (max w175595 cS) (max w809109 (max w929975 w591178)), ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp sc₂ w660186
  classical
  obtain ⟨sc₁, h1, h2, h3, h4, h5, w911673, h7, w376869, w560890⟩ :=
    w277847 c (by omega) w sc sc₂ g hyp.w654594 hyp.eta w660186
  have w713276 := w234599 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp
  haveI w449987 : ∀ γ : w820567 κ Ps sc.n, NeZero (w115894 (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨w713276 γ⟩
  obtain ⟨w223361, w257789, w217323, Z, w117843, hu, hinl, w990265, w168011⟩ :=
    w057328.w049136 w g sc.T sc.n Ps q X V hyp.w405995
  obtain ⟨w387038, w637970, w123988, w176871⟩ :=
    w916902 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp sc₂ w660186 sc₁ h1 h2 h3 h4 h5 w911673 h7 w376869 w560890 w449987
  have w404303 : w369767 (fun t γ => w117843 γ t) := w063112.w812984 w168011
  have hunif : ∀ γ, w369767 (w117843 γ) := (w357961.w080701.w834876.mp w404303).1
  obtain ⟨hsplit, w454766, w870783, -⟩ := w057328.w889322.w558970 w387038 w117843 w404303
  have hfix := w057328.w889322.w643388 w387038 w117843 w404303 Z w990265
  choose y hy hy' using fun x => w176871 x (w117843 (Sum.inr x)) (hunif (Sum.inr x))
  have w935674 : (w381257 Finset.univ fun i => w387038.part (Sum.inr i) (w117843 (Sum.inr i))) =
      w381257 Finset.univ fun i => w381257 Finset.univ (y i) := by
    congr 1
    funext i
    exact hy i
  obtain ⟨hcard, w061662⟩ := w772902 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp
  have w018976 := w970366 c (by omega) w sc sc₂ g cF y hyp.w654594 w660186 hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h4 ▸ h.2⟩)
  have w545104 : (w381257 Finset.univ fun α => w387038.part (Sum.inl α) (w117843 (Sum.inl α))) = w.w551967 J X := by
    unfold w178017.w551967
    congr 1
    funext α
    rw [hinl α]
    exact w637970 α (X α)
  have hsq : w225675 (w381257 Finset.univ fun i => w387038.part (Sum.inr i) (w117843 (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [w870783]
    calc ∑ i, w225675 (w387038.part (Sum.inr i) (w117843 (Sum.inr i))) ^ 2
        ≤ ∑ _i : Ps × κ × Fin (2 * sc.n + 1),
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := w387038.w803044 (Sum.inr i) (w117843 (Sum.inr i)) (hunif (Sum.inr i))
          rwa [w660186.1.2.1, w660186.1.2.2.2.1] at this
      _ = (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 8 := w061662
      _ = (sc.T ^ 4) ^ 2 := by ring
  have w216720 : 0 ≤ sc.T ^ 4 := by have := sc.w487912; positivity
  refine ⟨{
    w223361 := w223361
    Z := Z
    w405995 := hu
    w421579 := (w381257 Finset.univ fun i => w387038.part (Sum.inr i) (w117843 (Sum.inr i)))
    w252960 := w454766
    fix := hfix
    w847700 := ?_
    approx := w935674 ▸ w018976
    w117843 := w117843
    w427814 := hinl
    w652718 := w990265
    w802675 := w168011
    Λ := w387038
    w971033 := ?_
    w077875 := w123988 }⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [hsq, hlt, w216720]
  · rw [hsplit, w545104]

end w883580.Field.v690086.w993584
