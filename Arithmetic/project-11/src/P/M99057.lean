import P.M87160
import P.M81211
import P.M04901
import P.M58801

section

noncomputable section
namespace w403962.v823908
open scoped NNReal BigOperators
open w357961 w357961.w560388.w846893 MvPolynomial

variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

private theorem w983127 {γ : ℝ} {Q : v129527 (w080701.w702044 p) fun _ : ι => n}
    (hQ : Q ∈ w271546 p _ _ 1 γ) :
    w928214 (κ := κ) (φ := φ) (s := s) p n Q ∈ w271546 p (w651953 ι κ φ n s) _ 1 γ :=
  w270500.w682818 (dep := w651953 ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ

private theorem w059951 [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (w080701.w702044 p)}
    (hP : P.totalDegree ≤ k) :
    w199037 p (fun _ : ι => n) (w080701.w702044 p) P ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => w606670.2 fun a ha => ?_
  rw [w423200.1 (w952297 (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem w496032 [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : v174850 fun _ : κ => n) :
    ev (w080701.w702044 p) (fun _ : κ => n)
        (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)) (monomial B 1) ∈
      w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 (k * v957260 p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : w548559.w265716 (w100584 p (fun _ : ι => m + 1) (w080701.w702044 p) (m + 1) Finset.univ)
      1 m (w317477 p (fun _ : ι => m + 1) (w080701.w702044 p) l) := by
    simpa using w278581 (p := p) (dep := fun _ : ι => m + 1) (K := w080701.w702044 p)
      (n := m + 1) Finset.univ l m
  have hz (c : κ) : w548559.w265716 (w100584 p (fun _ : ι => m + 1) (w080701.w702044 p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (w317477 p (fun _ : ι => m + 1) (w080701.w702044 p)) (ρ c)) := by
    simpa using w600693.w724631 (w270500.w994173 (p := p)) zero_le_one hu (hρ c)
  refine w270500.w435199 (fun _ => le_rfl) hz (w606670.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem w373627 : w042320 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => w983127 (w059951 hn ?_),
    fun B => w983127 (w496032 ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end w403962.v823908
