import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

namespace w941637

variable {F M : Type} [Field F] [Field M] [Algebra F M] (A : Finset M)

theorem up {c c' : ℕ} (h : c ≤ c') : w950745 F (c • v510590 id A) ⊆ w950745 F (c' • v510590 id A) :=
  w950745.mono (nsmul_le_nsmul_left (w259036 id A) h)

theorem v185148 {z : M} (h : z ∈ Algebra.adjoin F (A : Set M)) : ∃ c : ℕ, z ∈ w950745 F (c • v510590 id A) := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, by simpa using w950745.v510590 id ha⟩
  | algebraMap c => exact ⟨0, by simpa using w950745.const c⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', (w367658 F _).add_mem (up A (by omega) ha) (up A (by omega) hb)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', add_nsmul (v510590 id A) c c' ▸ w950745.mul ha hb⟩

theorem int {z : M} (h : IsIntegral (Algebra.adjoin F (A : Set M)) z) : ∃ c : ℕ, z ∈ w950745 F (c • v510590 id A) := by
  obtain ⟨p, hp, h0⟩ := h
  choose c hc using fun i => v185148 A (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup c, fun v w573381 => not_lt.1 fun h => ?_⟩
  have h1 : 1 < v z := by exact_mod_cast (Real.one_le_exp (nsmul_nonneg (w259036 id A) _ v)).trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at h0
  refine absurd (v.map_sum_lt (g := v z ^ p.natDegree) (by positivity) fun i hi => ?_) (by rw [h0]; simp)
  have h2 : v (p.coeff i) < v z := by exact_mod_cast (up A (Finset.le_sup hi) (hc i) v w573381).trans_lt h
  rw [map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)

end w941637

open w941637 in
theorem w104615 : w296238 := by
  intro F M _ _ _ A B hA
  simp only [w618655, mem_setOf_eq, w950745.w509514, id]
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simpa using w950745.v122109⟩
  | insert b B _ ih =>
    obtain ⟨c, f, w085608, hf, hB⟩ := ih
    obtain ⟨y, w253539, hy⟩ := (isAlgebraic_adjoin_iff.1 (hA.1 b)).exists_integral_multiple
    obtain ⟨c₁, h1⟩ := v185148 A y.2
    obtain ⟨c₂, h2⟩ := int A hy
    have h3 := up A (c₁.le_add_right c₂) h1
    refine ⟨c + (c₁ + c₂), f * y, mul_ne_zero w085608 fun e => w253539 (Subtype.ext e), ?_⟩
    rw [add_nsmul, Finset.forall_mem_insert, mul_assoc]
    exact ⟨w950745.mul hf h3, w950745.mul hf (up A (c₂.le_add_left c₁) h2), fun a ha =>
      mul_right_comm f a y ▸ w950745.mul (hB a ha) h3⟩

end w439130.w034418.v610620
