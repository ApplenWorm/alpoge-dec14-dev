import P.M86133
import P.M32220

noncomputable section

namespace w439130.w893729.v234420

open Module w902588

namespace w261695

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]

theorem w894356 (L : w325526) : w169090 k (0 : v211053 k K) = Submodule.span k {(1 : K)} := by
  apply le_antisymm
  · intro f hf
    rw [L.w335429 k K] at hf
    obtain ⟨c, rfl⟩ := L.w596665 k K f fun P => by simpa using hf P
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using w990532 (F := K) L.w335429 L.w041664 (1 : k)

theorem w018049 (L : w325526) : finrank k (w169090 k (0 : v211053 k K)) = 1 := by
  rw [w894356 L]
  exact finrank_span_singleton one_ne_zero

end w261695

open w261695 in
theorem w116163 : w791722 := by
  intro L k K _ _ _ _ X w hg
  have hK : X.K.v957260 = 2 * (w236986 k K : ℤ) - 2 := L.w350606 k K X
  refine ⟨?_, ?_, ?_⟩
  · exact L.w581873 k K _
  · rintro rfl
    have h := L.w263489 k K X X.K
    rw [sub_self, w018049 L, hK] at h
    have h1 : finrank k (w169090 k X.K) = w236986 k K := by omega
    unfold Frame.R
    have e : ((1 : ℕ) : ℤ) • X.K + 0 = X.K := by
      ext P
      simp
    rw [e]
    exact h1
  · intro hw
    have w795580 : ((w : ℤ) • X.K + 0).v957260 = w * (2 * (w236986 k K : ℤ) - 2) := by
      rw [add_zero, v211053.w276862, hK]
    have hlt : 2 * (w236986 k K : ℤ) - 2 < ((w : ℤ) • X.K + 0).v957260 := by
      rw [w795580]
      have hg' : (2 : ℤ) ≤ w236986 k K := by exact_mod_cast hg
      have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
      nlinarith
    have h := L.w556807 k K _ hlt
    rw [w795580] at h
    unfold Frame.R
    have e : ((dim (w236986 k K) w : ℕ) : ℤ) = (2 * w - 1) * (w236986 k K - 1) := by
      unfold dim
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * w), Nat.cast_sub (by omega : 1 ≤ w236986 k K)]
      ring
    have : (finrank k (w169090 k ((w : ℤ) • X.K + 0)) : ℤ) = (dim (w236986 k K) w : ℕ) := by
      rw [h, e]
      ring
    exact_mod_cast this

end w439130.w893729.v234420
