import P.M97261
import P.M80337
import P.M35008
import P.M04784
import P.M53693
import P.M10951

namespace w892023

open w217432 w239205 w123946 w242173.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : w870640} [NumberField M]
  {E : ℚ → w340002} {θ : w811617 n → w340002} {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w123946.w829584 n)} {θ' : w811617 n' → w340002}
  {Φ' : v419327 M →* AddMonoid.End (w811617 n' ⧸ w123946.w829584 n')} {e : w340002 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

def w549993 (Ω : Matrix n n ℂ) (y : w811617 n →ₗ[ℚ] w811617 n) : Prop :=
  ∀ φ : w811617 n →ₗ[ℚ] w811617 n, w900565 Ω φ → Commute φ y

section
omit [DecidableEq n] [DecidableEq n']

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → w811617 n →ₗ[ℚ] w811617 n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → w811617 n' →ₗ[ℚ] w811617 n'}

theorem w704419.w199804 (h : w704419 Ω P J j) (l) : w549993 Ω (j l) := fun _ k =>
  LinearMap.ext ((h.v957874 h).1 k l)

theorem w876982 (y : w811617 n →ₗ[ℚ] w811617 n') : ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ w123946.w829584 n, N • y a ∈ w123946.w829584 n' := by
  obtain ⟨-, b, -, hb⟩ := w363929 (n := n)
  choose m m0 hm using fun i => w663529.w876982 (y (b i))
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => m0 i, fun a ha => ?_⟩
  rw [← b.sum_repr a, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hb a ha i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hz, map_smul, Int.cast_smul_eq_zsmul, smul_comm, hc, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hm i) _) _

theorem w326726 (h : w421579 Ω) {φ : w811617 n →ₗ[ℚ] w811617 n} (k : ∀ y, w549993 Ω y → Commute φ y) : w900565 Ω φ := by
  obtain ⟨P, J, j, t⟩ := w139339 h
  exact (t.v957874 t).2 fun l => LinearMap.congr_fun (k _ (t.w199804 l)).eq

end w892023
