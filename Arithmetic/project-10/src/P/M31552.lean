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

theorem w234772 (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (w080701.w702044 p)) (hP : P.totalDegree ≤ k) :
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

theorem w811746 (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : v174850 (fun _ : κ => n)) :
    ev (w080701.w702044 p) (fun _ : κ => n) (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c))
      (monomial B 1) ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 (k * v957260 p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, w548559.w265716 (w100584 p (fun _ : ι => m + 1) (w080701.w702044 p) (m + 1) Finset.univ) 1 m
      (w317477 p (fun _ : ι => m + 1) (w080701.w702044 p) l) := fun l => by
    have h := w278581 (p := p) (dep := fun _ : ι => m + 1) (K := w080701.w702044 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, w548559.w265716 (w100584 p (fun _ : ι => m + 1) (w080701.w702044 p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (w317477 p (fun _ : ι => m + 1) (w080701.w702044 p)) (ρ c)) := fun c => by
    have h := w600693.w724631 (w270500.w994173 (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : w080701.w702044 p)) ∈ w271546 p (fun _ : κ => m + 1) (w080701.w702044 p) 1 (v957260 p 1 B) := by
    refine w606670.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact w270500.w435199 (fun _ => le_rfl) hz hA

end w164802

theorem w039961 : w270486 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact w414860 (w234772 hn _ h1)
  · intro B
    exact w414860 (w811746 ρ hρ hn B)

end w439130.w949381
