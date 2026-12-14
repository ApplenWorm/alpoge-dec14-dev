import P.M52004
import P.M29784
import P.M62452
import P.M06476
import P.M39144

namespace w892023

open w217432 w123946 w242173.K Matrix w136695
set_option linter.unusedSectionVars false
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ → k} {θ : w811617 n → k}
  {L : AddSubgroup (w811617 n)} {R : Finset (w811617 n)}

theorem w329396 (h : w702885 r E θ) : E 0 = 1 := by simpa [h.add, h.one] using (h.add 1 0).symm

theorem w307330 (h : w702885 r E θ) (m : ℕ) (t : ℚ) : E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using w329396 h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem w896446 (h : w702885 r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := w307330 h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← w329396 h]
    congr 1
    push_cast
    ring

theorem w973756 (h : w702885 r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    w702885 r (fun t => g (E t)) fun a => g (θ a) :=
  w702885.v074346 (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem w143807 (m : ℕ) (x : w811617 n) : (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem w547089 {m : ℕ} (hm : m ≠ 0) (a : w811617 n) : ∃ b, a = m • b := ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem w286834 (h : w702885 r E θ) {U : w811617 n →ₗ[ℚ] w811617 n} {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ w829584 n → U a - a ∈ w829584 n) {a : w811617 n} (ha : m • a ∈ w829584 n) :
    ∃ y ∈ w829584 n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + w419095 a y) = 1 := by
  obtain ⟨b, rfl⟩ := w547089 (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := w663529.w901582 ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← w896446 h (2 * m ^ 2 * t + s), w143807, e2]
  congr 1
  simp only [w584172, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem w417666 {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) : ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l => h (w711555.w623558.1 l))

end w892023
