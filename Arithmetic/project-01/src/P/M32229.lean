import P.M75688
import P.M72208

namespace w595962

open w242173.K

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : v748001 g k C Γ}

theorem v748001.w966209 {l : V (Fin g)} (hl : X.map l = 0) (t : V (Fin g)) :
    v159054 1 (16 • l) (v159054 1 t (w385834 X.Ω)) = ex (2 * sym ((16 : ℝ) • t) l) • v159054 1 t (w385834 X.Ω) := by
  conv_rhs => rw [← (v748001.w770401 (X := X)).2 l hl]
  rw [w883849, w883849, add_comm, w561525.w129431 _ t, w066929, w561525.w370283, smul_smul, ← w561525.w958366]
  congr 2
  push_cast
  ring

theorem w348252 : w176208 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (w529675 (Fin g) (16 * k))) : ∀ c : _ → ℂ, F = ∑ b, c b • v159054 1 (v749107 b) (w385834 X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → w101243 X.map.ker ((16 : ℝ) • v749107 b)) → F ∈ Submodule.span ℂ (Set.range X.v414582) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : w101243 X.map.ker ((16 : ℝ) • v749107 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ : ∃ l, X.map l = 0 ∧ 1 - ex (2 * sym ((16 : ℝ) • v749107 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl => (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (sym ((16 : ℝ) • v749107 a) l : ℂ) = _ * (n : ℂ) by linear_combination hn)
      refine ih (fun b => (1 - ex (2 * sym ((16 : ℝ) • v749107 a) l))⁻¹ * (c b *
        (ex (2 * sym ((16 : ℝ) • v749107 b) l) - ex (2 * sym ((16 : ℝ) • v749107 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, w561525.w760938]
        simp only [w561525.w006831, v748001.w966209 hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (ex (2 * sym ((16 : ℝ) • v749107 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.w499241.v814383 (m := 16 * k) ⟨8 * k, by ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.v262091.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end w595962
