module
public import P.M31020
public import P.M29594

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem w823365 {Ξ w264715 : W.M.F} (h : w560912.w880964 Ξ w264715) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, w560912.w746031 Ξ w264715 (u i)) : w560912.w746031 Ξ w264715 (w381257 s u) := by
  unfold w381257
  have hl : ∀ i ∈ s.toList, w560912.w746031 Ξ w264715 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.w906249 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.w867545 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem w415094 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) (v : v617641) :
    w560912.w746031 (S.w379132 (w868153 U) lam ι 0 (r + 1)) (S.w975828 (w868153 U) ι (low p 0 (r + 1)))
      (w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v) := by
  obtain ⟨c, N, hN, he⟩ := w920300.w047857.w396527.w086250 S (ι := ι) (r := r) hW hUo hUI w112801 v
  rw [he]
  have w339905 := (S.w358224 (ι := ι) w112801 0 (r + 1)).1
  refine w560912.w746031.symm (w823365 w339905 _ _ fun i _ => w339905.w426290 ?_ _)
  exact S.w573650 (ι := ι) w112801 (hN i)

end w920300.w047857.w204877
