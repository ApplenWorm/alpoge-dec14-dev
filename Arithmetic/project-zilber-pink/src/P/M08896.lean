module
public import P.M44968
public import P.M01645
public import P.M94726

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w502652 {K : Type} [Field K] {W : w058570 K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.v133105 (w381257 s u) = w381257 s fun i => c.v133105 (u i) := by
  unfold w381257
  induction s.toList with
  | nil => simp [c.w272226]
  | cons x l ih => simp [List.map_cons, List.foldr_cons, c.w046540, ih]

namespace w178017
variable (w : w178017) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem w762173 (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) :
    w.v896483 P n a E = (w.core P).v133105 (Cone.v896483 (w.sys P hP) n a fun o α => E α o) := by
  unfold w178017.v896483 Cone.v896483
  rw [w502652]
  congr 1
  funext α
  simp only [w178017.v439092, dif_pos hP]

theorem w335658 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w369767 fun o α => E α o) : (w.v896483 P n a E).v463997 = 0 := by
  rw [w762173 w P hP, ((w.core P).w823708 _).2]
  exact w521195.v463997 ((Cone.w339247 (w.sys P hP) ha).w252960 _ hE)

theorem w555798 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w369767 fun o α => E α o) :
    w225675 (w.v896483 P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [w762173 w P hP, ((w.core P).w870966 _ 0).2]
  exact Cone.w555798 (w.sys P hP) ha h hE

theorem w781491 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w369767 fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.v896483 P n a E).v008408 ∧
      ∫ t, t ^ (2 * k) ∂(w.v896483 P n a E).v008408 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * w225675 (w.v896483 P n a E) ^ (2 * k) := by
  rw [w762173 w P hP, ((w.core P).w823708 _).1, ((w.core P).w870966 _ 0).2]
  exact Cone.w533841 (w.sys P hP) ha hE k

theorem w682671 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w.v896483 P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.v896483 P n a E := by
  rw [w762173 w P hP, w762173 w P hP, ← Cone.w682671 (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem w908778 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) (hb : ∀ α, w849085 n (b α))
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    dist (w.v896483 P n a E) (w.v896483 P n b E) ^ 2 = ∑ α, Cone.w521941 (P : ℕ) n (a α) (b α) := by
  rw [w762173 w P hP, w762173 w P hP, (w.core P).w188693.dist_eq]
  exact Cone.w908778 (w.sys P hP) ha hb hE
end w178017

end w883580
