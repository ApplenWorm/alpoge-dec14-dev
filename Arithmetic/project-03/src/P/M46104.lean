module
public import P.M73127
public import P.M20434

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable (k) in
def w632560 (x : F) {ι : Type} (f : ι → F) (δ : ι → k) (α : v921748 k F → F) : Prop :=
  α ∈ w365380 k F ∧ ∀ c, w081683 k x (f c • α) = δ c

theorem w116060 {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    ∃ m j : ℕ, n * m + j + p = p * n + 1 ∧ n + 2 ≤ j ∧ j ≤ 2 * n + 1 ∧ m + 2 ≤ p := by
  have h1 : p + n + 1 ≤ p * n := by nlinarith
  have w245098 := Nat.mod_lt (p * n - p - n - 1) (by omega : 0 < n)
  have w157548 := Nat.div_add_mod (p * n - p - n - 1) n
  refine ⟨(p * n - p - n - 1) / n, (p * n - p - n - 1) % n + n + 2, by omega, by omega,
    by omega, ?_⟩
  by_contra hc
  have h2 : n * p ≤ n * ((p * n - p - n - 1) / n + 1) := Nat.mul_le_mul_left n (by omega)
  rw [mul_add, mul_one, mul_comm n p] at h2
  omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : w903725 k x) {ι : Type} {f : ι → F}
  {δ : ι → k} {α β : v921748 k F → F}
include hx

theorem w632560.w479618 {n M : ℕ} (hM : M + p = p * n + 1)
    (hf : w943667 k x n ≤ Submodule.span k (Set.range f)) (hα : w632560 k x f δ α)
    (hβ : w632560 k x f δ β) {h : F} (hh : h ∈ w943667 k x M) :
    w081683 k x (h • α ^ p) = w081683 k x (h • β ^ p) := by
  obtain ⟨φ, hφ⟩ := w060696 hx hα.1
  obtain ⟨ψ, hψ⟩ := w060696 hx hβ.1
  refine w862122 hx hM hα.1 hβ.1 (fun g hg => ?_) h hh
  have heq : Set.EqOn φ ψ (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    rw [hφ, hψ, hα.2, hβ.2]
  have := LinearMap.eqOn_span heq (hf hg)
  rwa [hφ, hψ] at this

theorem w632560.w171988 (hg : 2 ≤ w236986 k F) {n m j : ℕ} (hn : 2 ≤ n)
    (hj : n + 2 ≤ j) (hM : n * m + j + p = p * n + 1)
    (hf : w943667 k x n ≤ Submodule.span k (Set.range f)) {κ : Type} {η : κ → F}
    (hη : w943667 k x j ≤ Submodule.span k (Set.range η)) (hα : w632560 k x f δ α) {b : ι}
    (hb : f b ∈ w943667 k x n) (hδ : δ b ≠ 0) :
    ∃ (σ : Fin m → ι) (i : κ), w081683 k x (((∏ s, f (σ s)) * η i) • α ^ p) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := w060696 hx (w975785 hα.1 p)
  have w579418 : ∀ g ∈ w943667 k x (n * m + j), w081683 k x (g • α ^ p) = 0 := by
    intro g hg'
    have heq : Set.EqOn φ (0 : F →ₗ[k] k)
        (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
      rintro _ ⟨q, rfl⟩
      rw [hφ, LinearMap.zero_apply]
      exact hcon q.1 q.2
    rw [← hφ]
    exact LinearMap.eqOn_span heq (w811230 hx hg hn hj hf hη m hg')
  apply hδ
  rw [← hα.2 b]
  exact w367868 hx hM hg hn hα.1 w579418 (f b) hb

end w439130.w250134
