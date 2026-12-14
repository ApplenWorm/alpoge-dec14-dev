module

public import P.M97185
public import P.M40657

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012.w288303
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p}

theorem w124728 (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S) :
    ∃ B : w036615, B.Is (fun o => (D.w696289.X o, D.w696289.T₀ o, D.Y o)) ∧
      w560912.w880964 (S.v040221 (B.top w.W)) (S.v040221 (B.v480196 w.W)) ∧
      ∀ v, D.w664428 D.Y ⊞₂ D.w664428 (fun o => (D.w248530 v o, D.w696289.T₀ o)) = S.v040221 (B.top w.W) := by
  classical
  have w029736 := D.w696289.w405995
  have hE : w369767 (v908891 (fun o => (D.w696289.X o, D.w696289.T₀ o)) D.w696289.T₁) :=
    w063112.w523873 w029736 (Equiv.prodAssoc (w778835 w.D N) w743383 w700772).symm
  obtain ⟨w076856, -, hind⟩ := w250976.1 hE
  have w388665 : w369767 D.Y := D.w696289.w154405 (.inr ())
  have w330897 : w357961.w080701.Indep (fun o => (D.w696289.X o, D.w696289.T₀ o)) D.Y :=
    hind.mono (fun _ _ h => h) (D.w696289.w380393 ())
  have hP : w369767 (v908891 (fun o => (D.w696289.X o, D.w696289.T₀ o)) D.Y) := w250976.2 ⟨w076856, w388665, w330897⟩
  have hT : w369767 fun o => (D.w696289.X o, D.w696289.T₀ o, D.Y o) :=
    w063112.w523873 hP (Equiv.prodAssoc (w778835 w.D N) w743383 (w778835 w.D (w340002 (.inr ()))))
  obtain ⟨B, hB, -⟩ := w369767.w503276 hT (v724198.w873154 hT.1)
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [one_smul] using w920300.w379801.w122012 S B 1
  · intro v
    let e : w778835 w.D (w340002 (.inr ())) → (w778835 w.D N × w743383) ≃ (w778835 w.D N × w743383) := fun y =>
      (Equiv.addRight (w909024 (w.v072991 1) N (D.ul v * w136914 (w.v072991 1) y))).prodCongr (Equiv.refl w743383)
    obtain ⟨w406998, w021286⟩ := Indep.w381272 w076856 w330897 e
    have hV : (fun o => e (D.Y o) (D.w696289.X o, D.w696289.T₀ o)) = fun o => (D.w248530 v o, D.w696289.T₀ o) := by
      funext o
      simp [e, w196957.w248530, w178017.w425505, w251105]
    rw [hV] at w406998 w021286
    have w254772 : w369767 (v908891 D.Y fun o => (D.w248530 v o, D.w696289.T₀ o)) := w250976.2 ⟨w388665, w406998, w021286.symm⟩
    rw [← (w920300.w379801.w457694 S w254772).1]
    show S.v040221 (w851296 w.tov166225.W _) = S.v040221 (B.top w.W)
    rw [w036615.Is.top hB]
    congr 1
    apply w715882
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hX, h0, hY⟩ := h
      simp only [v908891, Prod.mk.injEq]
      refine ⟨hY, ?_, h0⟩
      simp only [w196957.w248530, w178017.w425505, w178017.w623945, w251105, hX, hY]
    · intro o o' h
      simp only [v908891, Prod.mk.injEq] at h
      obtain ⟨hY, hX, h0⟩ := h
      refine Prod.ext ?_ (Prod.ext h0 hY)
      simp only [w196957.w248530, w178017.w425505, w178017.w623945, w251105, hY] at hX
      exact (add_right_cancel hX : D.w696289.X o = D.w696289.X o')

end w920300.v705012.w288303
