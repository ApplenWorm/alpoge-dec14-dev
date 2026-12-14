module

public import P.M78387
public import P.M00916

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w032252

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w652956 {w : w178017} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' w856897 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]
    (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {S Λ e : ℝ} (h : v974137 y S Λ e)
    (hS : Real.log (Fintype.card (w546849 N ch q w856897)) ≤ S) :
    v974137 (w918634 N ch q q' w856897 y ρ) S (Λ + 2 * ρ) e := by
  classical
  have hcomap : ∀ {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (ξ : w889322 w Γ) (f : Γ' → Γ)
      (hf : ∀ X : w131897 → Γ', w369767 X → w369767 fun o => f (X o)) {Λ' e' : ℝ},
      v974137 ξ S Λ' e' → v974137 (ξ.v663963 f hf) S Λ' e' := by
    intro Γ Γ' _ _ ξ f hf Λ' e' hξ X X' hX hX' τ h0 h1 hτ
    refine hξ _ _ (hf X hX) (hf X' hX') τ h0 h1 (le_trans ?_ hτ)
    unfold v780494
    refine MeasureTheory.measureReal_mono ?_
    intro o ho heq
    exact ho (congrArg f heq)
  let F : (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897 → ∀ k : σ × Fin N, ZMod (q k.1) :=
    fun p => w162626 N ch q q' w856897 (p.2, w967665 N ch q q' p.1)
  have hF : ∀ V : w131897 → (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897, w369767 V →
      w369767 fun o => F (V o) := by
    intro V hV
    have hV' : w369767 (v908891 (fun o => (V o).1) (fun o => (V o).2)) := hV
    obtain ⟨h1, h2, h3⟩ := w250976.mp hV'
    have hK := w466073 N ch q q' _ h1
    have hI : Indep (fun o => (V o).2) (fun o => w967665 N ch q q' (V o).1) :=
      Indep.symm (Indep.mono (Y := fun o => w967665 N ch q q' (V o).1) (Y' := fun o => (V o).2) h3
        (fun _ _ e => congrArg (w967665 N ch q q') e) (fun _ _ e => e))
    have hP : w369767 (v908891 (fun o => (V o).2) (fun o => w967665 N ch q q' (V o).1)) :=
      w250976.mpr ⟨h2, hK, hI⟩
    exact w649529 N ch q q' w856897 _ hP
  have hG : v974137 (v477383.push (v477383.w062687 ρ Prod.snd (y.v663963 F hF))) S (Λ + 2 * ρ) e :=
    v477383.w911124 (v477383.w498021 ρ Prod.snd hS (hcomap y F hF h))
  have key : ∀ Z : w131897 → ∀ k : σ × Fin N, ZMod (w686745 N ch q q' k), w369767 Z →
      (w918634 N ch q q' w856897 y ρ).Y Z = (v477383.push (v477383.w062687 ρ Prod.snd (y.v663963 F hF))).Y Z := by
    intro Z w512847
    obtain ⟨U, hU, w129980⟩ := w264918 (w546849 N ch q w856897) w512847.1
    have hZU : w369767 (v908891 Z U) := w250976.mpr ⟨w512847, hU, w129980.symm⟩
    have w658860 : w369767 (v908891 U Z) := w250976.mpr ⟨hU, w512847, w129980⟩
    rw [w479969 N ch q q' w856897 y ρ U Z w658860, v477383.w870069 _ Z U hZU]
    rfl
  intro X X' hX hX' τ h0 h1 hτ
  rw [key X hX, key X' hX']
  exact hG X X' hX hX' τ h0 h1 hτ

end w920300.v468098.w032252
