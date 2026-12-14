module

public import P.M40987

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w708254

variable {R : w913560} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ} {α γ : σ}

abbrev w130799 (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}

def split (w713276 : α ≠ γ) : Unit ⊕ Unit ⊕ w130799 α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, w713276.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', w713276.symm]

omit [Fintype σ] in
theorem w210637 {β : Type} (w713276 : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : w130799 α γ => f δ) ∘ (split w713276).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  obtain ⟨s, rfl⟩ := (split w713276).surjective δ
  rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases s with _ | _ | ⟨δ, h, h'⟩ <;> simp [split, *, w713276.symm]

theorem w796348 (w713276 : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have w038678 : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + ((if δ = α then d * m α else 0) - if δ = γ then d * m γ else 0) := fun δ => by
    by_cases h : δ = α
    · simp only [h, Function.update_self, w713276, hs, ite_true, ite_false]
      ring
    · by_cases h' : δ = γ
      · simp only [h', Function.update_of_ne w713276.symm, Function.update_self, w713276.symm, ite_true, ite_false]
        ring
      · simp only [Function.update_of_ne h, Function.update_of_ne h', h, h', ite_false]
        ring
  simp only [w038678, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem w866733 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.v115716 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.w300071 fun i => z α i + Real.log (u i)) :
    R.w206550 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : w130799 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun _ h => h.1, hu.and (h1.mono fun _ h => h.2), hd, w512847.2.1 γ, h2⟩
  convert w512847.comp (split w713276).toEmbedding using 1 <;> funext s <;> rcases s with _ | _ | _ <;> rfl

theorem w042204 {w w' y : ℕ → ℝ} (hw : R.w300071 w) (hw' : R.w300071 w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.w300071 y := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hw'.1, h] with i h₀ h₁ using h₀.trans h₁.1
  · filter_upwards [hwc, h] with i h₀ h₁ using h₁.2.trans h₀

theorem w425288 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) {χ : v998482}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.v490046 (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (w913560.w189246 w512847 α (fun i x => χ i * x γ) (fun i x y h => congrArg _ (h γ w713276.symm)) ⟨1, ?_⟩).1
  refine w913560.w045432.mono' (w512847.w905906 γ).v746011 (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hχ, w016296.w171240] with i hi w513829
  refine measureReal_mono fun ω hω => ?_
  by_contra small
  rw [Set.mem_ofPred_eq, not_lt] at small
  rw [Set.mem_ofPred_eq, one_mul, div_lt_iff₀ w513829, Int.cast_mul, abs_mul] at hω
  have := mul_le_mul_of_nonneg_left small (mul_nonneg w513829.le (abs_nonneg (χ i : ℝ)))
  linarith

end w357961.w075803.w708254
