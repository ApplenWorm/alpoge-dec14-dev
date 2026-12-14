module
public import P.M03453
public import P.M72227
public import P.M54249
public import P.M62551

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

variable {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem split {Q₂ Q w397086 : ℕ} [NeZero Q₂] [NeZero Q] [NeZero w397086]
    (y : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) (y₀ : w889322 w (w502244.Box fun _ : w386538 Φ β r => w397086))
    (y₁ : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q)) (A : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂)
    (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086)
    (hU : w369767 fun o => (A o, (B' o, Z o))) :
    w530770 (y.Y A ⊞₂ (y₀.Y Z ⊞₂ w851296 w.A.tow058570 B')) (y.Y A ⊞₂ y₁.Y (fun o => w961946 (B' o) (Z o))) = w225675 (y.Y A) ^ 2 + w530770 (y₀.Y Z ⊞₂ w851296 w.A.tow058570 B') (y₁.Y (fun o => w961946 (B' o) (Z o))) ∧
      w530770 (y.Y A ⊞₂ (y₀.Y Z ⊞₂ w851296 w.A.tow058570 B')) (y.Y A) = w225675 (y.Y A) ^ 2 ∧
      w530770 (y.Y (fun o => w961946 (A o) (w961946 (B' o) (Z o))) ⊞₂ (y₀.Y Z ⊞₂ w851296 w.A.tow058570 B')) (y.Y (fun o => w961946 (A o) (w961946 (B' o) (Z o)))) = w225675 (y.Y (fun o => w961946 (A o) (w961946 (B' o) (Z o)))) ^ 2 ∧
      w225675 (y.Y (fun o => w961946 (A o) (w961946 (B' o) (Z o)))) = w225675 (y.Y A) := by
  obtain ⟨hA, hV, hI⟩ := w250976.1 hU
  obtain ⟨hB, w512847, -⟩ := w250976.1 hV
  have w182151 : w369767 fun o => w961946 (B' o) (Z o) :=
    w686590 (A := B') (V := Z) hV fun z α => ((z α).val : ZMod Q)
  have hU' : w369767 fun o => (w961946 (A o) (w961946 (B' o) (Z o)), (B' o, Z o)) := by
    refine w369767.w461396 hU fun ω ω' => ?_
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1, h2, h3], h2, h3⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, h2, h3⟩
      funext α
      have := congrFun h1 α
      simp only [w961946] at this
      rw [h2, h3] at this
      exact add_right_cancel this
  obtain ⟨hA', -, hI'⟩ := w250976.1 hU'
  have w118882 : w704569 Z (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.snd h
  have w953869 : w704569 B' (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.fst h
  have w787838 : w704569 (fun o => w961946 (B' o) (Z o)) (fun o => (B' o, Z o)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]
  have hs : v050344 (fun o => (B' o, Z o)) (y₀.Y Z ⊞₂ w851296 w.A.tow058570 B') :=
    (w140289 _).1.box _ (_root_.w920300.w648824.w662499.w858294 w118882 (y₀.fix Z w512847)) _ (_root_.w920300.w648824.w662499.w858294 w953869 (w866599 hB.1))
  have ht : v050344 (fun o => (B' o, Z o)) (y₁.Y fun o => w961946 (B' o) (Z o)) :=
    _root_.w920300.w648824.w662499.w858294 w787838 (y₁.fix _ w182151)
  have h0 : v050344 (fun o => (B' o, Z o)) (0 : w.A.M.F) := (w140289 _).1.zero
  have n746359 : w521195 (y.Y A) := w755866 w.A.prod (y.mean A hA)
  have w653908 : w521195 (y.Y A ⊞₂ y.Y A) := w755866 w.A.prod (by rw [w560912.w115079, y.mean A hA, add_zero])
  have w022538 : w521195 (y.Y fun o => w961946 (A o) (w961946 (B' o) (Z o))) := w755866 w.A.prod (y.mean _ hA')
  have w183188 : w521195 ((y.Y fun o => w961946 (A o) (w961946 (B' o) (Z o))) ⊞₂
      (y.Y fun o => w961946 (A o) (w961946 (B' o) (Z o)))) :=
    w755866 w.A.prod (by rw [w560912.w115079, y.mean _ hA', add_zero])
  have w427552 := y.fix A hA
  have w617631 := y.fix _ hA'
  refine ⟨?_, ?_, ?_, w414997 y _ _ hA' hA⟩
  · rw [(w986775 hI n746359 n746359 w653908 w427552 w427552 hs ht).2.1, w206583]
  · have := (w986775 hI n746359 n746359 w653908 w427552 w427552 hs h0).2.1
    rwa [w360789, w044525 _ (0 : w.A.M.F), w468558, add_zero, w206583] at this
  · have := (w986775 hI' w022538 w022538 w183188 w617631 w617631 hs h0).2.1
    rwa [w360789, w044525 _ (0 : w.A.M.F), w468558, add_zero, w206583] at this

end w920300.v468098.w990366.w027765
