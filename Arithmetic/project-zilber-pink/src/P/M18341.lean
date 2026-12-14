module
public import P.M63944
public import P.M91243
public import P.M59972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w696642
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w346984 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    (Λ : w.w889322 sc ν w340002 a w257478) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (hinj : Function.Injective pos)
    (hpos : ∀ α, K.w677233 (w340002 (pos α))) (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω)
    (w300802 : w369767 (fun o => ((fun γ => X γ o), (fun α => W α o)))) :
    w530770 (w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 hpos) fun α => X (pos α)))
             (w.w420401 p (Λ.v749107 (w367733 w X pos W))) =
      w530770 (w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 hpos) (w993869 w X pos W)))
        (w.w420401 p (Λ.v749107 X)) := by
  classical
  obtain ⟨w178899, w448513, w418712⟩ := w250976.mp w300802
  have w815779 : ∀ γ, w369767 (X γ) := (w834876.mp w178899).1
  let w333506 : (κ → w778835 w.D ω) → ∀ γ, w778835 w.D (w340002 γ) := fun u γ =>
    if h : ∃ α, pos α = γ then w909024 (w.v072991 1) (w340002 γ) (w136914 (w.v072991 1) (u h.choose)) else 0
  obtain ⟨g, hg, w198414⟩ := w707265 w178899 w418712 fun u => Equiv.addRight (w333506 u)
  have w393345 : ∀ γ, w205776 g (X γ) = w367733 w X pos W γ := by
    intro γ
    funext o
    have h1 : w205776 g (X γ) o = X γ o + w333506 (fun α => W α o) γ := congrFun (congrFun hg o) γ
    rw [h1]
    unfold w367733
    simp only [w333506]
    split_ifs with h
    · rfl
    · exact add_zero _
  have w948687 : ∀ α, w205776 g (W α) = W α := fun α => by
    funext o
    exact congrFun (congrFun w198414 o) α
  have w123988 : ∀ α, w205776 g (w993869 w X pos W α) = X (pos α) := by
    intro α
    funext o
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    have hch : hex.choose = α := hinj hex.choose_spec
    have h1 : X (pos α) (g.1.symm o) = w251105 (w.v072991 1) (X (pos α) o) (w136914 (w.v072991 1) (W α o)) := by
      have h := congrFun (w393345 (pos α)) o
      rw [show w367733 w X pos W (pos α) = w.w425505 1 (X (pos α)) (w.w623945 1 (W α)) by
        unfold w367733; rw [dif_pos hex, hch]] at h
      exact h
    have h2 : W α (g.1.symm o) = W α o := congrFun (w948687 α) o
    show w251105 (w.v072991 1) (X (pos α) (g.1.symm o)) (-w136914 (w.v072991 1) (W α (g.1.symm o))) = X (pos α) o
    rw [h1, h2]
    simp only [w251105]
    rw [add_assoc, ← w575385, add_neg_cancel, w757679, add_zero]
  have hUf : ∀ α, w369767 (w993869 w X pos W α) := by
    intro α
    have h : w205776 g⁻¹ (X (pos α)) = w993869 w X pos W α := by
      rw [← w123988 α]
      funext o
      simp [w205776, Equiv.Perm.inv_def]
    rw [← h]
    exact (w815779 (pos α)).w205776 g⁻¹
  have hu : g • K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 hpos) (w993869 w X pos W) =
      K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 hpos) fun α => X (pos α) := by
    simp only [w178017.w613840.w978769, w093033]
    congr 1
    funext α
    rw [w178017.w223076.eqv _ g _ (hUf α), w123988 α]
  have w573381 : g • Λ.v749107 X = Λ.v749107 (w367733 w X pos W) := by
    simp only [w178017.w889322.v749107, w093033]
    congr 1
    funext γ
    rw [Λ.eqv γ g (X γ) (w815779 γ), w393345 γ]
  rw [← hu, ← w573381, w058570.v050755, w058570.v050755, v166225.w925127, v166225.w925127, w058570.w808764]

end w883580.Field.v690086.w993584.w696642
