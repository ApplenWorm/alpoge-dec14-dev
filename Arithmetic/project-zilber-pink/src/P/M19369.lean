module
public import P.M91243
public import P.M08145

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w728545
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w731188 (w : w178017 L) (p : v921748 L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : w131897 → w778835 w.D q}
    {Y : w131897 → w778835 w.D q'} (hXY : w369767 (v908891 X Y)) (hP : w147085 p ∣ q') :
    Indep (fun o => w487558 p X o - w487558 p Y o) X := by
  obtain ⟨R, _, e, he⟩ := w883580.Field.w460478.w531099 (w.v072991 1) p.1.ι hP
  obtain ⟨_, hY, w418712⟩ := w250976.1 hXY
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  have w676859 : w369767 fun o => e (Y o) := w357961.w080701.w063112.w523873 hY e
  obtain ⟨hC, -, -⟩ := w250976.1 (show w369767 (v908891 (fun o => (e (Y o)).1) fun o => (e (Y o)).2) from w676859)
  have hCX : Indep (fun o => (e (Y o)).1) X :=
    w418712.symm.mono (fun ω ω' h => by simp only [h]) (w357961.w080701.w063112.w656511 X)
  have hS := (Indep.w381272 hC hCX fun x =>
    Equiv.subLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (w136914 (w.v072991 1) x))).2
  refine hS.mono (fun ω ω' h => ?_) (w357961.w080701.w063112.w656511 X)
  simp only [Equiv.subLeft_apply, he] at h
  have key : ∀ o, w487558 p X o - w487558 p Y o = RingHom.kerLift p.1.ι
      (Ideal.Quotient.mk (RingHom.ker p.1.ι) (w136914 (w.v072991 1) (X o)) -
        Ideal.Quotient.mk (RingHom.ker p.1.ι) (w136914 (w.v072991 1) (Y o))) := by
    intro o
    simp only [map_sub, RingHom.kerLift_mk, w487558, w178017.w623945]
  rw [key ω, key ω', h]

end w883580.Field.v690086.w993584.w728545
