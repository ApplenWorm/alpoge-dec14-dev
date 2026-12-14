import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

namespace w500499

variable {G : Type} [AddCommGroup G] {C w351783 : Set G} {r : ℕ} {I : (Fin (r + 1) → G) → ℝ} (h : Inter C w351783 I)
include h

theorem w829821 (A : Fin (r + 1) → G) (j : Fin (r + 1)) (B : G) :
    I (Function.update A j B) = I (Fin.cons B (Fin.tail (A ∘ Equiv.swap 0 j))) := by
  rw [← h.symm (Equiv.swap 0 j), Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right,
    ← Fin.update_cons_zero ((A ∘ Equiv.swap 0 j) 0), Fin.cons_self_tail]

theorem hom (A : Fin (r + 1) → G) (hA : ∀ j, A j ∈ C) (j : Fin (r + 1)) {B : G} (hB : B ∈ C) {a : ℕ} (ha : 0 < a) :
    I (Function.update A j (a • B)) = a * I (Function.update A j B) := by
  simp only [w829821 h]
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [succ_nsmul, h.add (Fin.tail (A ∘ Equiv.swap 0 j)) (fun _ => hA _) _ (h.tov144735.v891801 hB ha) _ hB, ih]
    push_cast
    ring

omit h [AddCommGroup G] in
theorem v509008 {ι : Type} (s : Finset ι) {A A' : ι → G} (hA : ∀ j, A j ∈ C) (hA' : ∀ j, A' j ∈ C) (j : ι)
    [∀ j, Decidable (j ∈ s)] : s.piecewise A' A j ∈ C := s.piecewise_cases A' A (fun x : G => x ∈ C) (hA' j) (hA j)

omit h [AddCommGroup G] in
theorem v959090 {ι : Type} [DecidableEq ι] {s : Finset ι} (A A' : ι → G) {j : ι} (hj : j ∉ s) :
    Function.update (s.piecewise A' A) j (A j) = s.piecewise A' A :=
  Function.update_eq_self_iff.2 (s.piecewise_eq_of_notMem _ _ hj).symm

end w500499

open w500499 in
theorem w494897 : w138202 := by
  intro G _ C w351783 r I h
  refine ⟨fun A hA j B hB B' hB' => ?_, fun A A' hA hA' he => ?_, fun A hA a ha => ?_⟩
  · simp only [w829821 h]
    exact h.add _ (fun _ => hA _) _ hB _ hB'
  · have : ∀ s : Finset (Fin (r + 1)), I A ≤ I (s.piecewise A' A) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.piecewise_insert, w829821 h]
        rw [← v959090 A A' hj, w829821 h] at ih
        exact ih.trans (h.mono _ (fun _ => v509008 s hA hA' _) _ (hA j) _ (hA' j) (he j))
    simpa using this Finset.univ
  · have : ∀ s : Finset (Fin (r + 1)), I (s.piecewise (fun j => a j • A j) A) = (∏ j ∈ s, (a j : ℝ)) * I A := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.piecewise_insert, hom h _ (fun _ => v509008 s hA (fun i => h.tov144735.v891801 (hA i) (ha i)) _) j (hA j)
          (ha j), v959090 A _ hj, ih, Finset.prod_insert hj, mul_assoc]
    simpa using this Finset.univ

end w439130.w034418.v610620
