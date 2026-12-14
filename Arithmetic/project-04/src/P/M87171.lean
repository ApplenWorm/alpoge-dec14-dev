module

public import P.M53224
import P.M25638

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

open w678855

private theorem w152215 {R : w913560} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.w300071 w) (hw' : R.w300071 w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.w300071 (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.w300071 (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have w513829 := (w913560.w508728 (R := R)).eventually_ge_atTop 1
  have w310956 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    w513829.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨w708254.w042204 hw hw' ?_, w708254.w042204 hw hw' ?_, ?_, ?_⟩
  · filter_upwards [w310956, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [w310956, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [w513829, w310956, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [w513829, hu, w310956, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c)
theorem w995138 (hn : 0 < R.n) {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → w453644} {z} (w512847 : R.v490046 Z z) {α γ : σ} (w713276 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.w300071 fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := w708254.w866733 w512847 w713276 h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact w708254.w873454 W hn h w512847 w713276 hP hw
  | inf u => exact w708254.w313002 W hn h w512847 w713276 hP hw

private theorem w590207 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → w453644} {v} (hV : R.v490046 V v) {α γ ξ : σ} (w832785 : α ≠ γ) (w154028 : α ≠ ξ)
    (w716894 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) (w118672 : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + w220534 u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, w197829, w337019, w226044⟩ := w152215 (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have w680020 : R.w300071 fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : w004246 (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [w118672] using hw
  have levels : ∀ l, w499190 (fun j => w (α, j)) l ≤ w499190 (fun j => w (ξ, j)) l := fun l => by simp only [w118672, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : v998482) i ≠ 0 := by simp
  have w631832 := w708254.w425288 hV w154028 (χ := -1) (by simpa [hξ] using w337019)
  have w634538 := w708254.w425288 hV w832785 (χ := w220534 u) (by simpa using w226044)
  set V₁ := Function.update V α (V α + (-1 : v998482) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + w220534 u • V γ) with hV₂
  have size₁ : R.v322820 ((1 : v998482) • V α + (-1 : v998482) • V ξ) (v α) := by simpa [hV₁] using w631832.w905906 α
  have size₂ : R.v322820 (V α + w220534 u • V γ) (v α) := by simpa [hV₂] using w634538.w905906 α
  have w002935 := (w889322.w845256 w631832).w381272 w716894 (β := 1) (χ := w220534 u) (w913560.w058786 1) one
    ⟨_, by simpa using (w708254.w866733 (u := u) w631832 w716894 h.1 hd hx w680020).w187910 ()⟩
  rw [one_smul] at w002935
  set V₃ := Function.update V₁ ξ (V₁ ξ + w220534 u • V₁ γ) with hV₃
  have sum : (1 : v998482) • V₃ α + (1 : v998482) • V₃ ξ = V α + w220534 u • V γ := by
    simp [hV₃, hV₁, w154028, w154028.symm, w832785.symm]
  have last : Function.update V₃ α (V α + w220534 u • V γ) = Function.update V₂ ξ (V₂ ξ + w220534 u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, w154028.symm, w832785.symm, Function.update_comm w154028]
  have w570189 := W.w941383 V α ξ 1 (-1) w w154028 (w889322.w845256 hV).1 hV.w519313 (w913560.w058786 1)
    (w913560.w058786 (-1)) one ⟨_, size₁⟩ levels
  have w780669 := W.w941383 V₃ α ξ 1 1 w w154028 w002935.1 w002935.2 (w913560.w058786 1) (w913560.w058786 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at w570189
  rw [sum, last] at w780669
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + w220534 u • V₂ γ)) w) :=
        (W.w995138 hn h hd w634538 w716894 hx w680020 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [w780669]
    _ = W.ν _ (W.K V₁ w) := W.w995138 hn h hd w631832 w716894 hx w680020 w hw'
    _ = W.ν _ (W.K V w) := by rw [w570189]

theorem w688395 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.w300071 w) (hw' : R.w300071 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tow678855.v155653 (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y w713276 w512847 hα hγ _ hy
  subst hα hγ
  obtain ⟨w544112, -, -, w226044⟩ := w152215 (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.tow678855.w220357 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := w913560.w069119 w512847.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => w544112
  have w024166 := hX (fun δ _ x => x δ) z w512847
  have w095853 := w708254.w425288 w024166 (α := .inl α) (γ := .inl γ) (by simpa) (χ := w220534 u) (by simpa using w226044)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + w220534 u • V (.inl γ)) with hV'
  have w002935 := w889322.w845256 w024166
  have w650965 := w889322.w845256 w095853
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have w325910 : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + w220534 u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, w650965, w002935, W.w798046 hn h hd _ _ w095853 fun _ => trivial,
    W.w798046 hn h hd _ _ w024166 fun _ => trivial, ?_, W.w273594 V _ A w002935.1 w002935.2 w325910, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.w273594 V' _ A w650965.1 w650965.2 w325910, restrict]
    rfl
  · rw [W.tow678855.w028864 w650965 (.inr l) fun j => y (α, j), W.tow678855.w028864 w002935 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.tow678855.w028864 w650965 (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [w593988.w803044, W.tow678855.w152492 (w889322.w845256 (w095853.w905906 (.inr l))), Fintype.sum_unique]
  · refine (W.tow678855.w152492 w650965 _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (w590207 W hn h hd w024166 (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end w370565

end w357961.w075803
