module

public import P.M69513

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def w264436 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def w135346 (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem w649526 (T : ∀ i, (∀ v, W i v) → ℚ) : w264436 T = ∑ i, w135346 T i := by
  funext z
  simp only [w264436, w135346, Finset.sum_apply]

theorem w312216 (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    w135346 T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem w195149 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : w135346 T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra w573381
  exact h (dite_eq_right fun w264725 => w573381 (w264725 v))

theorem w514601 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : w135346 T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := w195149 h v
  exact ⟨(z v).2, rfl⟩

theorem w492503 [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    w264436 T (fun v => ⟨i, x v⟩) = T i x := by
  rw [w649526, Finset.sum_apply, Fintype.sum_eq_single i, w312216]
  intro j hj
  by_contra w713276
  exact hj (w195149 w713276 (Classical.arbitrary V)).symm

theorem w321852 {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : w264436 T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [w649526, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using w514601 hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem w332335 [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    w488702 A (w264436 T) = ∑ i, w488702 (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [w649526, w776273]
  refine sum_congr rfl fun i _ => ?_
  rw [w153710 A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => w514601]
  simp only [w312216]

end w357961
