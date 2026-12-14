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
  have hl : ∀ (δ : Unit ⊕ Unit ⊕ w130799 α γ) i,
      Loc (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : w130799 α γ => Z δ) δ i) := by
    rintro (_ | _ | δ) i
    exacts [hL i, hY i, w512847.1 δ i]
  have hc := h.comp hl (split w713276).symm.toEmbedding
  rwa [w210637 w713276 L Y Z, w210637 w713276 p q fun δ => R.v115716 (z δ)] at hc

theorem w873454 (hn : 0 < R.n) (h : (v921748.fin u).v364617 R) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hP : R.w206550 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : w130799 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + w220534 u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, w240261, -, w811480⟩ := hP.w333755
  have hi : R.w212643 (Function.update (Function.update Z γ (Z γ)) α (Z α + w220534 u • Z γ)) := by
    have hs := w512847.w519313.w381272 w512847.1 w713276 (β := 1) (χ := w220534 u) (w913560.w058786 1)
      (Filter.Eventually.of_forall fun i => by simp)
    rw [one_smul] at hs
    rwa [Function.update_eq_self]
  have hu := w124643 w512847 w713276 ((hP.w187910 ()).1 ()) (w512847.1 γ) hP.w265512
  exact w439267 W hn h hP.depth w512847 w713276 (hP.w037897.mono fun i hi => hi.ge) w240261 hdt hw
    (hP.w187910 ()) w811480 (w512847.w905906 γ) rfl rfl hi hu (by rw [Function.update_eq_self])

theorem w313002 (hn : 0 < R.n) (h : (v921748.inf u).v364617 R) (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hP : R.w206550 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : w130799 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (w220534 u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, w240261, w811480, -⟩ := hP.w333755
  have hL := hP.w093031 ()
  set F := Function.update (Function.update Z γ (Z α)) α (w220534 u • Z α + Z γ) with w517647
  have hswap : Z ∘ (Equiv.swap α γ).toEmbedding = Function.update (Function.update Z γ (Z α)) α (Z γ) := by
    funext δ
    by_cases hα : δ = α
    · subst hα; simp
    by_cases hγ : δ = γ
    · subst hγ; simp [Function.update_of_ne w713276.symm]
    · simp [Function.update_of_ne hα, Function.update_of_ne hγ, Equiv.swap_apply_of_ne_of_ne hα hγ]
  have hi : R.w212643 F := by
    have hc := w512847.w519313.comp w512847.1 (Equiv.swap α γ).toEmbedding
    rw [hswap] at hc
    have hs := hc.w381272 (fun δ i => ?_) w713276 (β := 1) (χ := w220534 u) (w913560.w058786 1)
      (Filter.Eventually.of_forall fun i => by simp)
    · rwa [Function.update_self, Function.update_of_ne w713276.symm, Function.update_self, one_smul, add_comm,
        Function.update_idem] at hs
    · by_cases hα : δ = α
      · subst hα; rw [Function.update_self]; exact w512847.1 γ i
      by_cases hγ : δ = γ
      · subst hγ; rw [Function.update_of_ne hα, Function.update_self]; exact w512847.1 α i
      · rw [Function.update_of_ne hα, Function.update_of_ne hγ]; exact w512847.1 δ i
  have hFs : ∀ δ, ∃ y, R.v322820 (F δ) y := by
    intro δ
    by_cases hα : δ = α
    · subst hα; exact ⟨_, by rw [w517647, Function.update_self]; exact hL⟩
    by_cases hγ : δ = γ
    · subst hγ; exact ⟨_, by rw [w517647, Function.update_of_ne hα, Function.update_self]; exact w512847.w905906 α⟩
    · exact ⟨_, by rw [w517647, Function.update_of_ne hα, Function.update_of_ne hγ]; exact w512847.w905906 δ⟩
  have e2 : (-w220534 u) • F γ + (1 : v998482) • F α = Z γ := by
    rw [w517647, Function.update_of_ne w713276.symm, Function.update_self, Function.update_self]
    funext i ω
    change -((u i : ℤ)) * Z α i ω + 1 * ((u i : ℤ) * Z α i ω + Z γ i ω) = Z γ i ω
    ring
  have w694113 : Function.update F γ ((-w220534 u) • F γ + (1 : v998482) • F α) =
      Function.update Z α (w220534 u • Z α + Z γ) := by
    rw [e2, w517647, Function.update_comm w713276.symm, Function.update_idem]
    exact Function.update_eq_self_iff.2 (Function.update_of_ne w713276.symm _ _).symm
  have hK : W.K (Function.update Z α (w220534 u • Z α + Z γ)) w = W.K F w := by
    rw [← w694113]
    refine W.w941383 F γ α (-w220534 u) 1 w w713276.symm hFs hi h.2.1.v480196 (w913560.w058786 1)
      (h.1.mono fun i hi => ?_) ⟨z γ, by rw [e2]; exact w512847.w905906 γ⟩ fun l => (hw l).1
    have hi' : 2 ≤ u i := hi
    change -((u i : ℤ)) ≠ 0
    omega
  have hu := w124643 w512847 w713276 (hL.1 ()) (w512847.1 α) hP.w944287
  exact w439267 W hn h hP.depth w512847 w713276 (hP.w037897.mono fun i hi => hi.ge) w240261 hdt hw
    hL w811480 (w512847.w905906 α) w240261 rfl hi hu hK

end w357961.w075803.w708254
