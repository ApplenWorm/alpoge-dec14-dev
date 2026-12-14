module
public import P.M37104
import P.M34458
import P.M88747
import P.M68071
import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w851247

open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}

theorem w629953 (S : w529625 w sc g c σ₀ w743383 w700772 N w340002 C p) (v : C) :
    S.E.w664428 S.E.Y ⊞₂ S.E.w664428 (fun o => (S.E.w248530 v o, S.E.w696289.T₀ o)) = w.w420401 p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.w826658, ← S.w800080] at hB
  obtain ⟨hX, w463705, w828171⟩ := w250976.1 S.E.w696289.w405995
  obtain ⟨w404670, -, w928306⟩ := w250976.1 w463705
  have hE : w369767 (v908891 S.E.w696289.X S.E.w696289.T₀) := w250976.2 ⟨hX, w404670, w828171.mono (w063112.w656511 _) (w063112.w918754 _ _)⟩
  have w702667 : Indep (v908891 S.E.w696289.X S.E.w696289.T₀) S.E.w696289.T₁ := (Indep.v084743 w828171 w928306).1
  have w676859 : Indep (v908891 S.E.w696289.X S.E.w696289.T₀) S.E.Y :=
    w702667.mono (w063112.w656511 _) (S.E.w696289.w380393 ())
  obtain ⟨-, w800729⟩ := Indep.w381272 hE w676859 fun y =>
    Equiv.prodCongr (Equiv.addRight (w909024 (w.v072991 1) N (S.E.ul v * w136914 (w.v072991 1) y))) (Equiv.refl w743383)
  have hind : Indep S.E.Y (v908891 (S.E.w248530 v) S.E.w696289.T₀) := w800729.symm
  have w286148 := (w878789 (W := w.A.res p.1.P) hind).1
  have hc : w851296 (w.A.res p.1.P) (v908891 S.E.Y (v908891 (S.E.w248530 v) S.E.w696289.T₀)) =
      w851296 (w.A.res p.1.P) fun o => (S.E.w696289.X o, S.E.w696289.T₀ o, S.E.Y o) := by
    apply w715882
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [v908891, w196957.w248530, w178017.w425505, w178017.w623945, h1, h2, h3]
    · intro o o' h
      simp only [v908891, Prod.mk.injEq] at h
      obtain ⟨hY, w221785, hT⟩ := h
      simp only [w196957.w248530, w178017.w425505, w178017.w623945, w251105, hY] at w221785
      simp only [add_left_inj] at w221785
      simp only [w221785, hT, hY]
  have hr : w.w420401 p (S.B.top w.W) = w851296 (w.A.res p.1.P) fun o => (S.E.w696289.X o, S.E.w696289.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact w405871 w.tov166225 p hB.v807956
  rw [hr, ← hc, w286148]

end w883580.Field.v690086.w993584.w851247
