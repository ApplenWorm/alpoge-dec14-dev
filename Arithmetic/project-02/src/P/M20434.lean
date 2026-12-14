module
public import P.M14472

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
theorem w282906 {x : F} {n j : ℕ} {f g : F} (hf : f ∈ w943667 k x n) (hg : g ∈ w943667 k x j) :
    f * g ∈ w943667 k x (n + j) := by
  unfold w943667 at *
  rw [Nat.cast_add, add_smul]
  exact w491780 hf hg

omit [IsAlgClosed k] [w523590 k F] in
theorem w961038 {x : F} {n j m : ℕ} {f : Fin m → F} {η : F}
    (hf : ∀ s, f s ∈ w943667 k x n) (hη : η ∈ w943667 k x j) :
    (∏ s, f s) * η ∈ w943667 k x (n * m + j) := by
  induction m with
  | zero => simpa using hη
  | succ m ih =>
    rw [Fin.prod_univ_succ, mul_assoc, show n * (m + 1) + j = n + (n * m + j) by ring]
    exact w282906 (hf 0) (ih fun s => hf s.succ)

theorem w811230 {x : F} (hx : w903725 k x) (hg : 2 ≤ w236986 k F) {n j : ℕ}
    (hn : 2 ≤ n) (hj : n + 2 ≤ j) {ι κ : Type} {f : ι → F} {η : κ → F}
    (hf : w943667 k x n ≤ Submodule.span k (Set.range f))
    (hη : w943667 k x j ≤ Submodule.span k (Set.range η)) (m : ℕ) :
    w943667 k x (n * m + j) ≤
      Submodule.span k (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add]
    refine hη.trans (Submodule.span_mono ?_)
    rintro _ ⟨c, rfl⟩
    exact ⟨(Fin.elim0, c), by simp⟩
  | succ m ih =>
    have hle : n + 2 ≤ n * m + j := hj.trans (Nat.le_add_left _ _)
    rw [show n * (m + 1) + j = n + (n * m + j) by ring, ← w429441 hx hn hle hg,
      Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hab := Submodule.mul_mem_mul (hf ha) (ih hb)
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine ⟨(Fin.cons i q.1, q.2), ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

end w439130.w250134
