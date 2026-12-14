module

public import P.M04735
public import P.M18355

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701

theorem w017861 {q D Ω P : ℕ} [NeZero q] [NeZero D] (hP : 1 ≤ P) (w976298 : 1 ≤ Ω) {X'' : w131897 → ZMod q}
    {Y₀ : w131897 → ZMod D} (hU : w369767 (v908891 X'' Y₀)) :
    let X : w131897 → ZMod q := fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)
    let τ₀ : ℝ := 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω)
    ∃ (C : w131897 → ℕ) (Y' : w131897 → ZMod D), w704569 C (v908891 X'' Y₀) ∧ Indep C X'' ∧ w704569 Y' (v908891 X Y₀) ∧
      w704569 Y₀ (v908891 X Y') ∧ w369767 (v908891 X Y') ∧
      ∃ (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ),
        v780494 (fun ω => f (X'' ω, C ω) ≠ (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω)) ≤ τ₀ ∧
        v780494 (fun ω => g (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  have hPp : 0 < P := hP
  have w765874 : 0 < Ω := w976298
  refine ⟨fun ω => w196986.v382616 P Ω (X'' ω) (Y₀ ω), fun ω => w196986.w525656 P Ω (X'' ω) (Y₀ ω),
    ?_, ?_, ?_, ?_, ?_, w196986.v776099 P Ω, w196986.v570701 P Ω, ?_, ?_⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show w196986.v382616 P Ω (X'' ω) (Y₀ ω) = w196986.v382616 P Ω (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have w238992 : w369767 (v908891 X'' fun ω => w196986.w328316 P Ω (X'' ω) (Y₀ ω)) :=
      hU.comp (w546029 (w196986.w286933 P Ω))
    obtain ⟨-, -, hind⟩ := w250976.1 w238992
    refine hind.symm.mono ?_ (w063112.w656511 X'')
    intro ω ω' h
    have h' : w196986.w328316 P Ω (X'' ω) (Y₀ ω) = w196986.w328316 P Ω (X'' ω') (Y₀ ω') := h
    show w196986.v382616 P Ω (X'' ω) (Y₀ ω) = w196986.v382616 P Ω (X'' ω') (Y₀ ω')
    unfold w196986.v382616
    rw [h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have w860464 : w196986.w881407 P (X'' ω) (Y₀ ω) = w196986.w881407 P (X'' ω') (Y₀ ω') := h1
    show w196986.w525656 P Ω (X'' ω) (Y₀ ω) = w196986.w525656 P Ω (X'' ω') (Y₀ ω')
    unfold w196986.w525656
    rw [w860464, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have w860464 : w196986.w881407 P (X'' ω) (Y₀ ω) = w196986.w881407 P (X'' ω') (Y₀ ω') := h1
    have h2' : w196986.w525656 P Ω (X'' ω) (Y₀ ω) = w196986.w525656 P Ω (X'' ω') (Y₀ ω') := h2
    unfold w196986.w525656 at h2'
    rw [w860464] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (w546029 (w196986.w706863 P))).comp (w546029 (w196986.w745083 P Ω))
  · refine le_trans (w196986.w775159 ?_) (w196986.w297925 P Ω hP w976298 hU)
    intro ω hω hg
    exact hω (w196986.w390191 P Ω hPp w765874 hg).1
  · refine le_trans (w196986.w775159 ?_) (w196986.w297925 P Ω hP w976298 hU)
    intro ω hω hg
    exact hω (w196986.w390191 P Ω hPp w765874 hg).2

end w883580
