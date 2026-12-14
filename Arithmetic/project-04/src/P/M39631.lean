module
public import P.M24373

@[expose] public section

namespace w387988.w875162.w287950

open w351061 Matrix

namespace w639727

theorem w965747 {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    w859511 (c • w) = w859511 w := by
  ext a
  simp only [w859511, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  refine exists_congr fun t => ?_
  rw [smul_comm t c w, smul_right_inj hc]

end w639727

open w639727 in
theorem w183462 : w639727 := by
  intro p _ ν hν
  set g : ℕ := Int.gcd (ν 0) (ν 1) with hg
  have w037184 : (g : ℤ) ∣ ν 0 := Int.gcd_dvd_left ..
  have w229154 : (g : ℤ) ∣ ν 1 := Int.gcd_dvd_right ..
  obtain ⟨a, ha⟩ := w037184
  obtain ⟨b, hb⟩ := w229154
  have hg0 : g ≠ 0 := by
    intro h0
    apply hν
    funext i
    fin_cases i <;> simp [ha, hb, h0]
  have w358853 : (g : ℤ) = ν 0 * Int.gcdA (ν 0) (ν 1) + ν 1 * Int.gcdB (ν 0) (ν 1) :=
    Int.gcd_eq_gcd_ab _ _
  have w313712 : a * Int.gcdA (ν 0) (ν 1) + b * Int.gcdB (ν 0) (ν 1) = 1 := by
    have w101753 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    apply mul_left_cancel₀ w101753
    generalize Int.gcdA (ν 0) (ν 1) = A at w358853 ⊢
    generalize Int.gcdB (ν 0) (ν 1) = B at w358853 ⊢
    rw [ha, hb] at w358853
    linear_combination -w358853
  have w619250 : (fun i => (ν i : ZMod p)) = (g : ZMod p) • ![(a : ZMod p), b] := by
    funext i
    fin_cases i <;> simp [ha, hb]
  have hgp : (g : ZMod p) ≠ 0 := by
    intro h0
    apply hν
    rw [w619250, h0, zero_smul]
  refine ⟨a, b, -Int.gcdB (ν 0) (ν 1), Int.gcdA (ν 0) (ν 1), by linarith, ?_, ?_, ?_⟩
  · have h0 : a.natAbs ≤ (ν 0).natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    have h1 : b.natAbs ≤ (ν 1).natAbs := by
      rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    omega
  · intro h0
    apply hν
    rw [w619250, h0, smul_zero]
  · rw [w619250, w965747 _ hgp]

end w387988.w875162.w287950
