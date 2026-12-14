import P.M83051
import P.M32220

namespace w439130.w902588

theorem v211053.w073840 {k F : Type} [Field k] [Field F] [Algebra k F] (D : v211053 k F)
    (h : ∀ P, 0 ≤ D P) : 0 ≤ D.v957260 := by
  unfold v211053.v957260 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => h P

theorem w048409 : w180190 := by
  intro hD w512847 hI hM k F _ _ _ _ E hE
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra w029106
  rw [hI k F] at hf
  have hnn : 0 ≤ (v964276 k f + E).v957260 := by
    apply v211053.w073840
    intro P
    rw [Finsupp.add_apply, v432712 w512847 w029106]
    have := (hf P).resolve_left w029106
    omega
  rw [v211053.w763942, hD k F f w029106] at hnn
  omega

end w439130.w902588
