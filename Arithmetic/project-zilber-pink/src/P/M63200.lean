import P.M04642
import P.M31552

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial w949381

namespace w599863
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem w904668 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ → WittVector p (v129527 (w080701.w702044 p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, w548559.w265716 (w100584 p (fun _ : ι => n) (w080701.w702044 p) n T) γ m (u i))
    {P : MvPolynomial σ (v608917 p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    w548559.w265716 (w100584 p (fun _ : ι => n) (w080701.w702044 p) n T) (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine w548559.w265716.v078602 fun a ha => ?_
  have w728137 : ∀ s : Finset σ, w548559.w265716 (w100584 p (fun _ : ι => n) (w080701.w702044 p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w548559.w265716.v122109
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).v712382 (by push_cast; ring)
  have hc : w548559.w265716 (w100584 p (fun _ : ι => n) (w080701.w702044 p) n T) 0 m (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact w548559.w789809 _ _
  refine (hc.mul (w728137 a.support)).mono (w270500.w994173 (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem w662509 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (v608917 p)) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : v174850 (fun _ : κ => n)) :
    ev (w080701.w702044 p) (fun _ : κ => n) (w345619 p n ρ) (monomial B 1) ∈
      w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 (k * v957260 p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, w548559.w265716 (w100584 p (fun _ : ι => m + 1) (w080701.w702044 p) (m + 1) Finset.univ) 1 m
      (w317477 p (fun _ : ι => m + 1) (w080701.w702044 p) l) := fun l => by
    have h := w278581 (p := p) (dep := fun _ : ι => m + 1) (K := w080701.w702044 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, w548559.w265716 (w100584 p (fun _ : ι => m + 1) (w080701.w702044 p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (w345619 p (m + 1) ρ c) := fun c => by
    have h := w904668 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : w080701.w702044 p)) ∈ w271546 p (fun _ : κ => m + 1) (w080701.w702044 p) 1 (v957260 p 1 B) := by
    refine w606670.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact w270500.w435199 (fun _ => le_rfl) hz hA

end w599863

theorem w188994 : w599863 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (w080701.w702044 p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact w414860 (w234772 hn _ h1)
  · intro B
    exact w414860 (w599863.w662509 ρ hρ hn B)

end w439130.w906888.v285448
