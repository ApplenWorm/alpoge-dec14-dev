module

public import P.M64375

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem w524088 (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) :
    w488702 A (c • T) = c • w488702 A T := by
  funext x
  simp [w488702, mul_sum, mul_left_comm]

theorem w684097 (A : ∀ v, X v → Y v → ℚ) : w488702 A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp [w488702]

theorem w776273 {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    w488702 A (∑ i ∈ s, T i) = ∑ i ∈ s, w488702 A (T i) := by
  funext x
  simp only [w488702, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem w700064 (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, Y v → Z v → ℚ) (T : (∀ v, Z v) → ℚ) :
    w488702 A (w488702 B T) = w488702 (fun v x z => ∑ y, A v x y * B v y z) T := by
  funext x
  simp only [w488702, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem w905932 {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) :
    w488702 (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, w488702 (fun v => A v (i v)) T := by
  funext x
  simp only [w488702, Finset.sum_apply, Fintype.prod_sum, sum_mul]
  exact sum_comm

theorem w521218 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ)
    (B : ∀ v, X' v → Y' v → ℚ) (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    w595371 (w488702 A S) (w488702 B T) = w488702 (fun v x y => A v x.1 y.1 * B v x.2 y.2) (w595371 S T) := by
  funext z
  simp only [w595371, w488702]
  rw [sum_mul_sum, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp [Equiv.arrowProdEquivProdArrow, prod_mul_distrib]
  ring

theorem w967469 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    w127807 (fun i => w488702 (A i) (T i)) = w488702 (fun v x y => ∏ i, A i v (x i) (y i)) (w127807 T) := by
  funext z
  simp only [w127807, w488702, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [prod_mul_distrib, Finset.prod_comm]
  rfl

theorem w245127 {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    w488702 A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun i => rfl).symm
  by_contra w713276
  obtain ⟨hA, hT⟩ := mul_ne_zero_iff.1 w713276
  exact hy (h y (fun v => prod_ne_zero_iff.1 hA v (mem_univ v)) hT)

theorem w350740 {X : V → Type} (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) (y₀ : ∀ v, Y v)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    w488702 A T x = (∏ v, A v (x v) (y₀ v)) * T y₀ := by
  simpa using w245127 A T x (fun _ : Unit => y₀) (fun _ _ _ => rfl)
    fun y hA hT => ⟨(), (h y hA hT).symm⟩

theorem w153710 {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ}
    (e : ∀ v, Y v → Z v) (he : ∀ v, Function.Injective (e v))
    (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    w488702 A U = w488702 (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine w245127 A U x (fun y v => e v (y v))
    (fun y y' hy => funext fun v => he v (congr_fun hy v)) fun z _ hU => ?_
  choose y hy using h0 z hU
  exact ⟨y, funext hy⟩

theorem w713528 [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (T : (∀ v, Y v) → ℚ) (x) :
    w488702 (fun v x y => if y = g v x then a v x else 0) T x
      = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  rw [w350740 _ T x (fun v => g v (x v))
    fun y hy _ => funext fun v => Classical.byContradiction fun w713276 => hy v (by simp [w713276])]
  simp

theorem w989085 {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(w488702 A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  have key (y : ∀ v, Y v) : |(∏ v, (A v (x v) (y v) : ℝ)) * T y| ≤ (∏ v, a v) * t := by
    have hp : ∏ v, |(A v (x v) (y v) : ℝ)| ≤ ∏ v, a v :=
      prod_le_prod₀ (fun v _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul, abs_prod]
    exact mul_le_mul hp (hT y) (abs_nonneg _) ((prod_nonneg fun v _ => abs_nonneg _).trans hp)
  calc |(w488702 A T x : ℝ)| = |∑ y, (∏ v, (A v (x v) (y v) : ℝ)) * T y| := by
        simp only [w488702, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    _ ≤ ∑ y, |(∏ v, (A v (x v) (y v) : ℝ)) * T y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : ∀ v, Y v, (∏ v, a v) * t := sum_le_sum fun y _ => key y
    _ = (∏ v, a v * Fintype.card (Y v)) * t := by
        rw [sum_const, card_univ, Fintype.card_pi, prod_mul_distrib, nsmul_eq_mul]
        push_cast
        ring

theorem w591188 (n : ℕ) (T : (∀ v, X v) → ℚ) :
    w857491 n T = w127807 (X := fun _ : Fin n => X) fun _ => T := rfl

end w357961
