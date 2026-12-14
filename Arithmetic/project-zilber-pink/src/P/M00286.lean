module
public import P.M44968
public import P.M01645
public import P.M94726
public import P.M90789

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

private theorem w947671 {K : Type} [Field K] {W : w058570 K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.v133105 (w381257 s u) = w381257 s fun i => c.v133105 (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp [c.w272226]
  | cons x l ih => simp [c.w046540, ih]

private theorem w154110 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (s : Finset ι) {u : ι → X}
    (h : ∀ i, u i = 0) : w381257 s u = 0 := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

namespace w178017
variable (w : w178017) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem w220655 (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) :
    w.v896483 P n a E = (w.core P).v133105 (Cone.v896483 (w.sys P hP) n a fun o α => E α o) := by
  unfold w178017.v896483 Cone.v896483
  rw [w947671]
  congr 1
  funext α
  simp [w178017.v439092, hP]

theorem w422331 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) (hb : ∀ α, w849085 n (b α))
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w.v896483 P n (a + b) E = w.v896483 P n a E ⊞₂ w.v896483 P n b E := by
  rw [w220655 w P hP, w220655 w P hP, w220655 w P hP, Cone.w422331 (w.sys P hP) ha hb hE,
    Core.w046540]

theorem w273869 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) (t : ℝ≥0)
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w.v896483 P n (t • a) E = t • w.v896483 P n a E := by
  rw [w220655 w P hP, w220655 w P hP, Cone.w273869 (w.sys P hP) ha t hE, Core.w460046]

theorem w469567 {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w.v896483 P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [w220655 w P hP]
  have h0 : Cone.v896483 (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.v896483
    exact w154110 _ fun α => Cone.w549911 (w.sys P hP) ((w834876.1 hE).1 α)
  rw [h0, Core.w272226]

theorem w989791 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) (g : w328301)
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    g • w.v896483 P n a E = w.v896483 P n a fun α => w205776 g (E α) := by
  rw [w220655 w P hP, w220655 w P hP, ← Core.w436187]
  congr 1
  exact (Cone.w339247 (w.sys P hP) ha).eqv g _ hE

theorem w333059 {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α))
    {E : σ ⊕ τ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w.v896483 P n a E = w.v896483 P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.v896483 P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [w220655 w P hP, w220655 w P hP, w220655 w P hP, Cone.w333059 (w.sys P hP) ha hE,
    Core.w046540]

end w178017

end w883580
