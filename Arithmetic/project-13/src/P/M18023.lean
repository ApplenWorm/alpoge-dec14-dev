import P.M44110

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w922522
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

theorem w501333 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod q}
    (h : w080701.w369767 (fun ω α => E α ω)) (β : σ) : w080701.w369767 (E β) :=
  h.comp (w080701.w904530 (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c =>
      ⟨fun _ => c, rfl⟩)

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
  {κ κ₁ : ℝ} {l : ℝ≥0}

theorem w521389 (hz : w216828 ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hF : w080701.w369767 (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl

theorem w202476 (hz : w216828 ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : w080701.w369767 (fun ω α => E α ω)) (w745764 : w080701.w369767 (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(w080701.H fun ω => E β ω - E' β ω) := by
  rw [w521389 hz E a β hE, w521389 hz E' a β w745764]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (w501333 hE β) (w501333 w745764 β)

theorem w155360 (hz : w216828 ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : w080701.w369767 (fun ω α => E α ω)) (w745764 : w080701.w369767 (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) *
        √(w080701.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0)
      (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(w080701.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i →
          (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ w745764 hc, show E ∘ i = E' ∘ i from funext fun x => x.elim,
          dist_self]
      simp
    | insert β s hβ ih =>
      have w217862 : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [w217862, hz.add E _ _ hE, hz.add E' _ _ w745764, Finset.sum_insert hβ]
      exact (w933315 _ _ _ _).trans (add_le_add (w202476 hz E E' a β hE w745764) ih)
  simpa using hsplit Finset.univ

end

theorem w717190 : w188507 := by
  intro hV w255325
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w346569, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE w745764 hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', w713911⟩ := w745764
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have w595742 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) w713911
  have w463900 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.w794754 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, w080701.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.w794754) := by
    intro α
    have h1 := w346569 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', w713911⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left w463900 (add_nonneg hp0 w595742)
    linarith
  refine (w155360 (S.w870895 P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(w080701.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.w794754)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.w176568 (p + p') := by
        rw [w143928.w176568, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring

end w439130.E.v208099.w727035.w922522
