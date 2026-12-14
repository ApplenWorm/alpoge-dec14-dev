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
  intro σ _ _ Z z α γ a w713276 w512847 w242464 w818650 _ hI
  subst w242464 w818650
  change W.ν _ (W.K (Function.update Z α (Z α + (1 : v998482) • Z γ)) a) = _
  rw [one_smul]
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => a (α, j), fun j => a (γ, j)]
  refine dist_le_zero.1 (w678855.w220357 W.tow678855 h _ _ 0 (Real.sqrt (∑ b, ∑ j : Fin R.n,
    ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := w913560.w069119 (τ := Fin m × Fin 2) w512847.1
    (w := fun k => w157387.w126445 R (z γ) k.2) fun k => w157387.w846360 hw hw' h2 k.2
  have hV : R.v490046 (Sum.elim Z X) _ := hX (fun δ _ x => x δ) z w512847
  have hV' := w157387.w355265 hV (Sum.inl_injective.ne w713276) (by
    filter_upwards [h2, h.1, w157387.w245233] with i hi hu w513829
    have : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (v921748.inf u).u i))
    change z γ i + _ ≤ z α i
    linarith)
  have hF := w678855.w889322.w845256 hV
  have hF' := w678855.w889322.w845256 hV'
  refine ⟨_, inferInstance, _, _, w157387.ext m a, w157387.ext m a, w157387.v003468 σ y,
    w157387.v003468 σ y, hF', hF, w798046 W hn h (h.2.2 u rfl) _ _ hV' fun _ => Set.mem_univ _,
    w798046 W hn h (h.2.2 u rfl) _ _ hV fun _ => Set.mem_univ _, ?_,
        w157387.w191701 W.tow678855 hF a,
    fun l => w157387.w840997 W.tow678855 hF hF' y l, fun l => ?_, fun l l' hl => ?_, fun l => ?_⟩
  · rw [w157387.w191701 W.tow678855 hF' a, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine (le_abs_self _).trans (Real.abs_le_sqrt (le_of_eq ?_))
    rw [w593988.w803044, w157387.w313084 W.tow678855 hF', ite_eq_left_iff]
    exact fun e => absurd rfl e
  · exact (w157387.w313084 W.tow678855 hF' y l l').trans (ite_eq_right_iff.2 fun e => absurd e hl)
  · rw [w157387.w342002 W hn h (w157387.w318733 w713276 h1 h2 l) hV
      (by simpa [y, w157387.ext, w157387.v003468] using hI) (fun j => by simp [y, w157387.ext,
          w157387.v003468])
      fun j => by simp [y, w157387.ext, w157387.v003468]]
    exact (dist_self _).le
theorem w479766 (hn : 0 < R.n) {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) {w w' : ℕ →
    ℝ} (hw : R.w300071 w)
    (hw' : R.w300071 w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tow678855.v155653 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.w688395 hn h hd hw hw' h1 h2
  | inf u => exact W.w960327 hn h hw hw' h1 h2
end w370565

end w357961.w075803
