module

public import P.M13559
public import P.M36053
public import P.M59972
public import P.M51880

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397.w545372
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L}

theorem w477136 (F : E.w168529) (k : ℕ) (ω ω' : w131897) :
    E.v163401 k F.X.w110366 ω = E.v163401 k F.X.w110366 ω' ↔ F.X.v163401 k ω = F.X.v163401 k ω' := by
  have hP : F.S.P = E.P := F.w451127
  simp only [w541013.v163401, v349236.w785909.w673210.v163401, v349236.w785909.w249855, funext_iff, w909024,
    v690086.w178017.w623945, w577046, Int.cast_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', hP]

theorem w157640 (F : E.w168529) (k : ℕ) : w851296 E.w.W (E.v163401 k F.X.w110366) = w851296 E.w.W (F.X.v163401 k) :=
  w715882 (fun ω ω' h => (w477136 F k ω ω').2 h) (fun ω ω' h => (w477136 F k ω ω').1 h)

theorem w082406 (F : E.w168529) (j : ℕ) :
    w851296 E.w.W (fun ω => (F.X.v163401 (j + 1) ω, F.X.V ω, F.X.A ω)) =
      w851296 E.w.W (E.v163401 (j + 1) F.X.w110366) ⊞₂ (w851296 E.w.W F.X.V ⊞₂ w851296 E.w.W F.X.A) := by
  have hu := F.X.w405995
  obtain ⟨-, w118877, hI⟩ := (w250976 (E := F.X.w110366) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω))).1 hu
  obtain ⟨-, -, hI'⟩ := (w250976 (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω))).1 w118877
  have h1 : w357961.w080701.Indep (F.X.v163401 (j + 1)) (fun ω => (F.X.V ω, F.X.A ω)) := by
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [v349236.w785909.w673210.v163401, h]
    · simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2.1]
  have h2 : w357961.w080701.Indep F.X.V F.X.A := hI'.mono (fun ω ω' h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1)
  rw [w157640 F (j + 1), ← (w878789 h2).1, ← (w878789 h1).1]

theorem w652383 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) :
    ∃ 𝒦 : Set E.w.W.M.F, w062227 𝒦 ∧ ∀ i, w851296 E.w.W (X i) ∈ 𝒦 := by
  have : E.w.W.IsDense := Ext.w175832 _
  obtain ⟨hU, hI⟩ := w834876.1 hX
  obtain ⟨𝒦, h, hx, -⟩ := w525773 (W := E.w.W) hI (x := fun i => w851296 E.w.W (X i))
    fun i => ⟨w386961 (hU i).1, w866599 (hU i).1⟩
  exact ⟨𝒦, h, hx⟩

end w920300.w541013.w928397.w545372

end
