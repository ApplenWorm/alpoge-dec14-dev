module
public import P.M87576
public import P.M11702
public import P.M43692

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w264789
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013.w415458

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section w255572

private theorem w251057 (sc : w816080) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.w654244
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.w899016 P hP
  linarith [(sc.w694196 P hP).2]

private theorem w645808 {E : w541013 L} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hi : i + E.m₁ < E.w646443) :
    (E.w889942 (τ, i)).2 ≠ i := by
  have h1 := E.w132638
  have hk : 1 ≤ (E.w646443 - 1 - i) / E.m₁ := by
    rw [Nat.one_le_div_iff (by omega)]
    omega
  have h2 : 1 * E.m₁ ≤ (E.w646443 - 1 - i) / E.m₁ * E.m₁ := Nat.mul_le_mul_right _ hk
  simp only [w541013.w889942]
  omega

private theorem w602617 {E : w541013 L} (F : E.w958371) (τ' : L ≃ₐ[ℚ] L) (j : ℕ) :
    (w637528 F.τ F.i F.f + w637528 F.V.1 F.V.2 F.r) τ' j ≤ F.m := by
  have w713276 : F.V.2 ≠ F.i := w645808 (E := E) (τ := F.τ) F.w431157
  have hf := F.w079639
  have hr := F.r_le
  simp only [Pi.add_apply, w637528]
  by_cases h1 : τ' = F.τ ∧ j = F.i
  · have h2 : ¬ (τ' = F.V.1 ∧ j = F.V.2) := fun h2 => w713276 (h2.2.symm.trans h1.2)
    rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

private theorem w165576 {E : w541013 L} (F : E.w958371) : w354910.w662836 E.g F.m F.y := by
  have hf := F.w079639
  have hr := F.r_le
  refine w481474.w680212 E fun τ' j => ?_
  simp only [w637528]
  split_ifs <;> omega

private theorem w993398 {E : w541013 L} (F : E.w958371) : w354910.w662836 E.g F.m F.s :=
  w481474.w680212 E fun τ' j => w602617 F τ' j

private theorem w114562 {E : w541013 L} (F : E.w958371) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.w807316 F.σ F.r F.V τ j k ≤ 1 := by
  unfold w541013.w807316
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.w364546 k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

private theorem w183203 {E : w541013 L} (F : E.w958371) : w354910.w662836 E.g F.m F.w456816 := by
  unfold w958371.w456816
  apply w777362.w528179.w958108 E
  · exact w114562 F
  · intro τ j k
    unfold w541013.w807316
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, Nat.lt_of_succ_lt hc.2⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.w208730 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · intro τ j k hk
    have hr := F.r_le
    unfold w541013.w807316
    rw [if_neg]
    rintro ⟨-, h⟩
    omega

private theorem w355349 {E : w541013 L} (F : E.w958371) : w354910.w662836 E.g F.m F.c := by
  unfold w958371.c
  apply w777362.w528179.w958108 E
  · intro τ j k
    split_ifs
    · exact zero_le_one
    · exact w777362.w528179.w282824 E F.r (fun _ _ k => F.w364546 k) τ j k
  · intro τ j k
    split_ifs
    · exact le_rfl
    · exact w777362.w528179.w221432 E F.r (fun _ _ => F.w208730) τ j k
  · intro τ j k hk
    split_ifs
    · rfl
    · exact w777362.w528179.w153292 E _ (le_trans F.r_le hk) τ j

private theorem w086354 {E : w541013 L} (F : E.w958371) : w668408 E.w E.sc F.m F.q₁ := by
  obtain ⟨h1, h2⟩ := F.adm
  obtain ⟨hs, -, -⟩ := F.side
  have hY : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (w251057 E.sc)
  have w684007 : 0 < F.q₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have w161946 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have w280692 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hlo : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    unfold w541013.Υ
    push_cast
    exact this
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge E.Υ 2 with w053036 | w053036
    · have w747623 : E.Υ = 1 := by omega
      have hq : F.q₁ = F.q := by    rw [F.q₁_eq, w747623, Nat.div_one]
      rw [hq]
      exact h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast w053036
      have hlt : F.q < (F.q₁ + 1) * E.Υ := by
        rw [F.q₁_eq]
        exact Nat.lt_div_mul_add w280692 |>.trans_eq (by ring)
      have hlt' : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by exact_mod_cast hlt
      have w501242 : E.sc.lo ≤ (E.Υ : ℝ) := by
        rcases le_or_gt E.sc.lo 1 with h | h
        · linarith
        · nlinarith
      have e1 : E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 < (F.q₁ : ℝ) + 1 := by
        have h4 : (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by
          calc (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) = E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 4 := by ring
            _ ≤ (F.q : ℝ) := hs
            _ < _ := hlt'
        exact lt_of_mul_lt_mul_right h4 (by positivity)
      have e2 : (E.Υ : ℝ) + 1 ≤ (E.Υ : ℝ) ^ 3 := by
        have hu0 : (0 : ℝ) ≤ E.Υ := by positivity
        have hsq : (4 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
        have h3 : (E.Υ : ℝ) * 4 ≤ (E.Υ : ℝ) * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hu0
        nlinarith
      have w694113 : E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) :=
        mul_le_mul_of_nonneg_left w501242 (by positivity)
      have w033666 : E.sc.Y ^ F.m * ((E.Υ : ℝ) + 1) ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
  · have w463900 : Real.log F.q₁ ≤ Real.log F.q :=
      Real.log_le_log (by exact_mod_cast w684007) (by exact_mod_cast w161946)
    calc (Fintype.card E.w.D : ℝ) * Real.log F.q₁ ≤ (Fintype.card E.w.D : ℝ) * Real.log F.q :=
          mul_le_mul_of_nonneg_left w463900 (by positivity)
      _ ≤ E.sc.T := h2

end w255572

theorem w221204 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    E.w323743 F.m F.y F.q ∧ E.w323743 F.m F.y F.q₁ ∧ E.w323743 F.m F.w456816 F.q ∧ E.w323743 F.m F.s F.q₁ ∧ E.w323743 F.m F.c F.q := by
  refine ⟨0, fun E _ F => ?_⟩
  have base : 1 ≤ F.m ∧ F.m ≤ E.sc.n ∧ (F.m : ℝ) ≤ E.Z := ⟨F.w562341, F.m_le_n, F.w032480⟩
  exact ⟨⟨base.1, base.2.1, base.2.2, w165576 F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, w165576 F, w086354 F⟩,
    ⟨base.1, base.2.1, base.2.2, w183203 F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, w993398 F, w086354 F⟩,
    ⟨base.1, base.2.1, base.2.2, w355349 F, F.adm⟩⟩

theorem w754420 {E : w541013 L} (F : E.w958371) : ∀ τ k μ, F.w456816 τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [w958371.w456816, w958371.s, w541013.w740982, w541013.v500975]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have w370123 := hc.2
    have hV : w637528 F.V.1 F.V.2 F.r τ j = F.r := by
      unfold w637528
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := w114562 F τ j k
    split_ifs with hk
    · calc E.w807316 F.σ F.r F.V τ j k * (E.w317654 j).indicator 1 μ
          ≤ 1 * (E.w317654 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.w807316 F.σ F.r F.V τ j k = 0 := by
      unfold w541013.w807316
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

end w920300.w541013.w264789

end
