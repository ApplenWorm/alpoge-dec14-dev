module
public import P.M05641
public import P.M08839
import P.M92744

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w606507

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p} (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S)

def w079477 : w628217 (w035765 p.1.P) S.R := (w628217.v254319 (Λ := w035765 p.1.P) (M := S.R))^[Q.b] Q.D.v932159

def w186325 : w628217 (w035765 p.1.P) S.R := (w628217.v254319 (Λ := w035765 p.1.P) (M := S.R))^[Q.b'] Q.E.v932159

theorem w937824 (v : C) : ∃ s : w637941 p.1.P,
    (w035765 p.1.P).up Q.b (s : OnePoint (w637941 p.1.P)) = Q.D.v749107 v ∧
      (w035765 p.1.P).up Q.b' (s : OnePoint (w637941 p.1.P)) = Q.E.v749107 v := by
  obtain ⟨s, h1, h2⟩ := Q.node (Q.D.ul v)
  refine ⟨s, ?_, ?_⟩
  · rw [w883580.Field.v690086.w993584.w155113.w830120, h1]
    rfl
  · rw [w883580.Field.v690086.w993584.w155113.w830120, h2]
    show _ = ((p.1.ι (Q.E.w696289.τ • Q.E.ul v) : w637941 p.1.P) : OnePoint (w637941 p.1.P))
    rw [Q.w691220]

theorem w077527 : Q.w079477.w106031 ∧ Q.w186325.w106031 := by
  exact ⟨w883580.Field.v690086.w993584.w155113.w361703 _ Q.D.w361703, w883580.Field.v690086.w993584.w155113.w361703 _ Q.E.w361703⟩

theorem w032411 : Q.w079477.v201174 = ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.v932159.v201174 ∧ Q.w186325.v201174 = ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.v932159.v201174 := by
  exact ⟨w883580.Field.v690086.w993584.w155113.w620601 _ Q.D.w361703, w883580.Field.v690086.w993584.w155113.w620601 _ Q.E.w361703⟩

theorem w793004 (y : S.R.F) : w225675 Q.w079477 = w225675 Q.D.v932159 ∧ w225675 Q.w186325 = w225675 Q.E.v932159 ∧
    w530770 Q.w079477 (w628217.w220534 (w035765 p.1.P) y) = w530770 Q.D.v932159 (w628217.w220534 (w035765 p.1.P) y) ∧
    w530770 Q.w186325 (w628217.w220534 (w035765 p.1.P) y) = w530770 Q.E.v932159 (w628217.w220534 (w035765 p.1.P) y) := by
  exact ⟨w883580.Field.v690086.w993584.w155113.w362796 _ _, w883580.Field.v690086.w993584.w155113.w362796 _ _,
    w883580.Field.v690086.w993584.w155113.w466530 _ _ _, w883580.Field.v690086.w993584.w155113.w466530 _ _ _⟩

theorem w932965 (s : OnePoint (w637941 p.1.P)) (z : S.R.F) :
    w628217.v748064 s (((((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0)) • z) Q.w079477 =
        ((p.1.P : ℕ) : ℝ) ^ Q.b * w628217.v748064 ((w035765 p.1.P).up Q.b s) z Q.D.v932159 ∧
      w628217.v748064 s (((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) • z) Q.w186325 =
        ((p.1.P : ℕ) : ℝ) ^ Q.b' * w628217.v748064 ((w035765 p.1.P).up Q.b' s) z Q.E.v932159 := by
  have hP : ∀ j : ℕ, (((p.1.P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := fun j => by
    have := p.1.P.2.pos
    positivity
  constructor
  · unfold w079477
    rw [w883580.Field.v690086.w993584.w155113.w821795, div_self (hP _), one_smul]
  · unfold w186325
    rw [w883580.Field.v690086.w993584.w155113.w821795, div_self (hP _), one_smul]

end w606507

end w920300.v705012
