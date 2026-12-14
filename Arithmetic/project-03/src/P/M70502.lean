module
public import P.M09964

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]

theorem w961978 {x y : L} (P : v921748 k L) {a b : k}
    (hx : P.v121985 (x - algebraMap k L a) = 1) (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : v921748 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    adjoin k {x, y} = ⊤ := by
  set M := adjoin k {x, y}
  have w755455 : x ∈ M := subset_adjoin k _ (Set.mem_insert x {y})
  have w167360 : y ∈ M := subset_adjoin k _ (Set.mem_insert_of_mem x rfl)
  have hM : M ≠ ⊥ := fun h => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h ▸ w755455)
    rw [← hc, ← map_sub, P.w621130] at hx
    exact zero_ne_one hx
  have := w523590.v121055 M hM
  let m := v838904.v957874 (k := k) M.val
  have hφ : ∀ f : M, m.φ f = f := fun _ => rfl
  have w423081 : ∀ Q, m.v163401 Q = m.v163401 P → Q = P := fun Q hQ => by
    have key : ∀ (z : L) (hz : z ∈ M) (c : k), P.1 (z - algebraMap k L c) < 1 →
        Q.1 (z - algebraMap k L c) < 1 := fun z hz c h => by
      have e : z - algebraMap k L c = m.φ (⟨z, hz⟩ - algebraMap k M c) := rfl
      rw [e, w509619, hQ, ← w509619, ← e] at *
      exact h
    refine hsep Q (key x w755455 a ?_) (key y w167360 b hy)
    rw [← P.v456744 (fun h => by simp [h, v921748.v121985] at hx), hx]
    exact one_pos
  have hx' : x - algebraMap k L a = m.φ (⟨x, w755455⟩ - algebraMap k M a) := rfl
  have he : m.e P = 1 := by
    have := m.w732177 P (⟨x, w755455⟩ - algebraMap k M a)
    rw [← hx', hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.w126749 P).le this.symm
  have hs : (m.w467770 (m.v163401 P)).toFinset = {P} :=
    Finset.ext fun Q => by simpa using ⟨w423081 Q, fun h => h ▸ rfl⟩
  have w795580 := w679043 m (m.v163401 P)
  rw [hs, Finset.sum_singleton, he] at w795580
  have hsurj := (m.w425789).1 (by exact_mod_cast w795580.symm)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨w, rfl⟩ := hsurj z
  exact w.2

end w439130.w250134
