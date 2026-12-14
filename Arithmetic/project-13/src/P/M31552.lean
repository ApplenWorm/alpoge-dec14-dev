import P.M72764
import P.M81211
import P.M04901
import P.M58801

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial

section w164802
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem w429155 :
    v602423 (κ := κ) (φ := φ) (s := s) p n =
      rename (w270500.w405203 (w103486 := fun _ : ι => n) (dep := w198376 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem w414860 {γ : ℝ} {Q : v129527 (w080701.w702044 p) (fun _ : ι => n)} (hQ : Q ∈ w271546 p _ _ 1 γ) :
    v602423 (κ := κ) (φ := φ) (s := s) p n Q ∈ w271546 p (w198376 ι κ φ n s) (w080701.w702044 p) 1 γ := by
  rw [w429155]
  exact w270500.w682818 _ hQ

theorem w234772 (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (w080701.w702044 p))
    (hP : P.totalDegree ≤ k) :
    w199037 p (fun _ : ι => n) (w080701.w702044 p) P ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := w952297 (p := p) (K := w080701.w702044 p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine w606670.2 fun a ha => ?_
  rw [w423200.1 h a ha]
  have w424746 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast w424746

end w164802

end w439130.w949381
