module

public import P.M24342

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w708254

open w678855

variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem w124643 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) {L Y : w453644} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.w265173 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : w130799 α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.v115716 (z δ)))) :
    R.w265173 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.v115716 (z δ)) γ q) α p) := by
  rw [← w210637 w713276, ← w210637 w713276]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, w512847.1 δ]

theorem w873454 (hn : 0 < R.n) (h : (v921748.fin u).v364617 R) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hP : R.w206550 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : w130799 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + w220534 u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, w240261, -, w811480⟩ := hP.w333755
  have hL := hP.w187910 ()
  have w002935 := (w889322.w845256 w512847).w381272 w713276 (β := 1) (χ := w220534 u) (w913560.w058786 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at w002935
  refine w439267 W hn h hP.depth w512847 w713276 (hP.w037897.mono fun _ h => h.ge) w240261 hdt hw hL w811480 (w512847.w905906 γ) rfl
    (by rw [Function.update_eq_self]; rfl) w002935.2 ?_ rfl
  have un := w124643 w512847 w713276 (hL.1 ()) (w512847.1 γ) hP.w265512
  rwa [Function.update_eq_self] at un

theorem w313002 (hn : 0 < R.n) (h : (v921748.inf u).v364617 R) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hP : R.w206550 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : w130799 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (w220534 u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, w240261, w811480, -⟩ := hP.w333755
  have hL := hP.w093031 ()
  have w002935 : w889322 R (Function.update (Function.update Z γ (Z α)) α (w220534 u • Z α + Z γ)) := by
    have w609890 := ((w889322.w845256 w512847).comp (Equiv.swap α γ).toEmbedding).w381272 w713276 (β := 1) (χ := w220534 u)
      (w913560.w058786 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert w609890 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, w713276.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine w439267 W hn h hP.depth w512847 w713276 (hP.w037897.mono fun _ h => h.ge) w240261 hdt hw hL w811480 (w512847.w905906 α) w240261
    rfl w002935.2 (w124643 w512847 w713276 (hL.1 ()) (w512847.1 α) hP.w944287) ?_
  have w381272 := W.w941383 _ γ α (-w220534 u) 1 w w713276.symm w002935.1 w002935.2 h.2.1.v480196 (w913560.w058786 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [w713276.symm] using w512847.w905906 γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) w381272
  rw [Function.update_comm w713276, Function.update_idem]
  simp [w713276.symm, v921748.v489398]

end w357961.w075803.w708254
