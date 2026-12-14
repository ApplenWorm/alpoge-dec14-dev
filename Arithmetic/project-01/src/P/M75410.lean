module

public import P.M87171
import P.M66659

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c)
theorem w960327 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (v921748.inf u).v364617 R) {w w' : ℕ → ℝ}
    (hw : R.w300071 w) (hw' : R.w300071 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tow678855.v155653 (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x w713276 w512847 hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [v921748.v490912, one_smul]
  refine dist_le_zero.1 (W.tow678855.w220357 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := w913560.w069119 w512847.1 fun k : Fin m × Fin 2 => w157387.w846360 hw hw' h2 k.2
  have w024166 : R.v490046 (Sum.elim Z C) _ := hC (fun β _ v => v β) z w512847
  have w095853 := w157387.w355265 w024166 (Sum.inl_injective.ne w713276) (by
    filter_upwards [h2, w157387.w245233] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have w002935 := w678855.w889322.w845256 w024166
  have w650965 := w678855.w889322.w845256 w095853
  have clean := @W.w798046 R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, w157387.ext m x, w157387.ext m x, w157387.v003468 σ y, w157387.v003468 σ y, w650965, w002935,
    clean _ _ w095853 fun _ => trivial, clean _ _ w024166 fun _ => trivial, ?_, w157387.w191701 _ w002935 x,
    w157387.w840997 _ w002935 w650965 y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [w157387.w191701 _ w650965, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [w593988.w803044, w157387.w313084 _ w650965, ite_eq_left rfl]
  · exact (w157387.w313084 _ w650965 y l l').trans (ite_eq_right e)
  · refine w157387.w342002 W hn h (w157387.w318733 w713276 h1 h2 l) w024166 ?_ (fun j => ?_) fun j => ?_
    · simpa [w157387.ext, w157387.v003468, y] using hx
    · simp [w157387.ext, w157387.v003468, y]
    · simp [w157387.ext, w157387.v003468, y]
theorem w479766 (hn : 0 < R.n) {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.w300071 w)
    (hw' : R.w300071 w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tow678855.v155653 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.w688395 hn h hd hw hw' h1 h2
  | inf u => exact W.w960327 hn h hw hw' h1 h2
end w370565

end w357961.w075803
