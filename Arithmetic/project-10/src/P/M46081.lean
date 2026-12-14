module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open w387988.w304991 WeierstrassCurve

private theorem w843003 (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    w708565 (C • W) = w708565 W :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit W C))

private theorem w670773 (a b : ℚ) {d : ℚ} (hd : d ≠ 0) :
    w708565 ⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ = w708565 ⟨0, 0, 0, a, b⟩ := by
  have h : (⟨Units.mk0 d hd, 0, 0, 0⟩ : VariableChange ℚ) •
      (⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, a, b⟩ := by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆] <;> field_simp
  rw [← h, w843003]

private theorem w292682 (a b : ℚ) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

private theorem w811406 (A B : ℤ) (h : w160820 A B ≠ 0) :
    ∃ A' B' : ℤ, w102580 A' B' ∧ w160820 A' B' ≠ 0 ∧
      w708565 (w923474 A' B') = w708565 (w923474 A B) := by
  induction hn : (w160820 A B).natAbs using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
  by_cases hr : w102580 A B
  · exact ⟨A, B, hr, h, rfl⟩
  simp only [w102580, not_forall, not_not] at hr
  obtain ⟨p, hp, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := hr
  have hdisc : w160820 (p ^ 4 * A') (p ^ 6 * B') = p ^ 12 * w160820 A' B' := by
    simp only [w160820]
    ring
  have h' : w160820 A' B' ≠ 0 := fun h0 ↦ h (by rw [hdisc, h0, mul_zero])
  have hlt : (w160820 A' B').natAbs < n := by
    rw [← hn, hdisc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact lt_mul_left (Int.natAbs_pos.2 h') (Nat.one_lt_pow (by norm_num) hp.one_lt)
  obtain ⟨A'', B'', hr, hd, hc⟩ := ih _ hlt A' B' h' rfl
  refine ⟨A'', B'', hr, hd, hc.trans ?_⟩
  have w269974 := w670773 (A' : ℚ) (B' : ℚ) (d := (p : ℚ)) (by exact_mod_cast hp.ne_zero)
  simpa [w923474] using w269974.symm

theorem w132746 : w530113 := by
  intro E hE
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : ℚ) := invertibleOfNonzero three_ne_zero
  obtain ⟨C, hC⟩ := E.exists_variableChange_isShortNF
  set a := (C • E).a₄
  set b := (C • E).a₆
  have hW : C • E = ⟨0, 0, 0, a, b⟩ := by
    ext
    exacts [hC.a₁, hC.a₂, hC.a₃, rfl, rfl]
  have hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hΔ := variableChange_Δ (W := E) (C := C)
    rw [hW, w292682] at hΔ
    intro h0
    rw [h0, mul_zero, eq_comm] at hΔ
    exact hE ((mul_eq_zero.1 hΔ).resolve_left (pow_ne_zero _ (Units.ne_zero _)))
  set d : ℚ := a.den * b.den with hd
  have w579870 : d ≠ 0 := by positivity
  have hA : ((a.num * a.den ^ 3 * b.den ^ 4 : ℤ) : ℚ) = d ^ 4 * a := by
    have ha : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
    push_cast
    rw [ha, hd]
    ring
  have hB : ((b.num * b.den ^ 5 * a.den ^ 6 : ℤ) : ℚ) = d ^ 6 * b := by
    have hb : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
    push_cast
    rw [hb, hd]
    ring
  set A := a.num * a.den ^ 3 * b.den ^ 4
  set B := b.num * b.den ^ 5 * a.den ^ 6
  have hAB : w160820 A B ≠ 0 := by
    have : (w160820 A B : ℚ) = d ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [w160820]
      push_cast
      rw [hA, hB]
      ring
    exact_mod_cast this ▸ mul_ne_zero (pow_ne_zero _ w579870) hab
  obtain ⟨A', B', hr, hd', hc⟩ := w811406 A B hAB
  refine ⟨A', B', hr, hd', hc.trans ?_⟩
  rw [← w843003 C E, hW, ← w670773 a b w579870, ← hA, ← hB]
  rfl

end w387988.w007212
