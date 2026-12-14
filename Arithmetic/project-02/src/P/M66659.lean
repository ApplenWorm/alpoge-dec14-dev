module

public import P.M03675

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w157387
open Function (update update_of_ne)

variable {R : w913560} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def v003468 {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : w678855 R) {V : σ ⊕ Fin m × Fin 2 → w453644}

theorem w191701 (h : w678855.w889322 R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.w273594 V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem w313084 (h : w678855.w889322 R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    w530770 (W.K V (v003468 σ y l)) (W.K V (v003468 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.w152492 h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [v003468, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [v003468, e]

theorem w840997 [DecidableEq σ] {α : σ} {Z : w453644} (h : w678855.w889322 R V) (h' : w678855.w889322 R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (v003468 σ y l) = W.K V (v003468 σ y l) :=
  W.w800217 h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def w126445 (R : w913560) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem w846360 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.w300071 w) (hw' : R.w300071 w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.w300071 (w126445 R w' b) := by
  refine w762782 hw' hw ?_
  filter_upwards [h2, w245233] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [w126445, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem w318733 {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (w713276 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    w991617 R u (Sum.elim z fun k : Fin m × Fin 2 => w126445 R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  w577127 := Sum.inl_ne_inr
  w345471 := Sum.inl_ne_inr
  w832785 := Sum.inl_injective.ne w713276
  w837989 := by simp
  w015134 := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, w245233] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, w245233] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end w357961.w075803.w157387
