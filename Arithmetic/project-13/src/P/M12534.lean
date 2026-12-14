import P.M19029
import P.M00680

section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655

namespace w134627

def w681076 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w957814 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    w681076 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem w379076 {σ : Type} (P Q : MvPolynomial σ ℤ) : w681076 (P + Q) ≤
    w681076 P + w681076 Q := by
  classical
  rw [w957814 (P + Q) _ support_add, w957814 P (P.support ∪ Q.support)
    Finset.subset_union_left, w957814 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w117407 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w681076 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w681076 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w681076]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w379076 _ _).trans (Nat.add_le_add_left ih _)

theorem w608056 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : w681076 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w681076]
  · simp [w681076, support_monomial, hc]

theorem w981166 {σ : Type} (P : MvPolynomial σ ℤ) : w681076 (-P) = w681076 P := by
  simp [w681076, support_neg]

theorem w556769 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : w681076 (rename e P) ≤
    w681076 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w117407 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, w608056]

theorem w903527 {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : v992012 g P) :
    v992012 g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (w556769 e P).trans h.2⟩

theorem w480969 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (w981166 P).le.trans h.2⟩

end w134627

end w439130.V.w618655.w798481
