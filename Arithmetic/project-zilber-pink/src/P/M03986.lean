module
public import P.M04735
public import P.M95603
public import P.M91621

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

theorem w316524 {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → ZMod q₁} {Y : w131897 → ZMod w073512}
    (hXY : w369767 (v908891 X Y)) (m : ℕ) [NeZero m] (hm₁ : m ≤ q₁) (w904298 : m ≤ w073512) :
    ∃ E₆ E' : w131897 → ZMod m, w369767 (v908891 E₆ E') ∧
      Indep E' (v908891 (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) E₆) ∧
      v780494 (fun ω => E₆ ω ≠ w398963 m (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) ω) ≤ (m : ℝ) / q₁ ∧
      v780494 (fun ω => E' ω ≠ w398963 m (w136914 Y) ω) ≤ (m : ℝ) / w073512 := by
  classical
  obtain ⟨hX, hY, w157515⟩ := w250976.1 hXY
  set Z : w131897 → ZMod q₁ := v156606 X fun ω => 6 * w136914 Y ω with w508491
  have w512847 : w369767 Z ∧ Indep Z Y := by
    exact Indep.w381272 hX w157515 fun y : ZMod w073512 => Equiv.addRight (((6 : ℤ) * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₁)
  obtain ⟨w161309, w772557, w511609⟩ := w264918 (ZMod m) hXY.1
  obtain ⟨F', hF', w963694⟩ := w264918 (ZMod m) (hXY.1.v908891 w772557.1)
  have hA : w369767 (v908891 (v908891 Z Y) w161309) := by
    refine w250976.2 ⟨w250976.2 ⟨w512847.1, hY, w512847.2⟩, w772557, ?_⟩
    refine (w511609.symm).mono ?_ (w063112.w656511 _)
    intro ω ω' e
    simp only [v908891, Prod.mk.injEq] at e ⊢
    simp [w508491, v156606, w136914, e.1, e.2]
  have hB : w369767 (v908891 (v908891 (v908891 Z Y) w161309) F') := by
    refine w250976.2 ⟨hA, hF', ?_⟩
    refine (w963694.symm).mono ?_ (w063112.w656511 _)
    intro ω ω' e
    simp only [v908891, Prod.mk.injEq] at e ⊢
    simp [w508491, v156606, w136914, e.1.1, e.1.2, e.2]
  let eqv : ((ZMod q₁ × ZMod w073512) × ZMod m) × ZMod m ≃ (ZMod w073512 × ZMod m) × (ZMod q₁ × ZMod m) :=
    { toFun := fun x => ((x.1.1.2, x.2), (x.1.1.1, x.1.2))
      invFun := fun y => (((y.2.1, y.1.1), y.2.2), y.1.2)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hC : w369767 (v908891 (v908891 Y F') (v908891 Z w161309)) := by
    have := w063112.w523873 hB eqv
    exact this
  obtain ⟨w929447, w483802, hind⟩ := w250976.1 hC
  obtain ⟨-, -, w807665⟩ := w250976.1 w483802
  obtain ⟨-, -, w539952⟩ := w250976.1 w929447
  have hψ : ∀ c : ZMod m, ∃ v, v < m ∧ ((v : ℕ) : ZMod m) = c ∧ ∀ v', v' < m → ((v' : ℕ) : ZMod m) = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    rw [← e, ZMod.val_natCast_of_lt hv']
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set E₆ := w768344.w990048 m (q₁ / m) (fun v : ℕ => (v : ZMod m)) Z w161309 with w529637
  set E' := w768344.w990048 m (w073512 / m) (fun v : ℕ => (v : ZMod m)) Y F' with w745764
  have u₆ : w369767 E₆ := w768344.w751670 (ZMod.card m) (Nat.mul_div_le q₁ m) hψ w512847.1 w772557 w807665
  have u' : w369767 E' := w768344.w751670 (ZMod.card m) (Nat.mul_div_le w073512 m) hψ hY hF' w539952
  have f₆ : w704569 (v908891 (w136914 Z) E₆) (v908891 Z w161309) := by
    intro ω ω' e
    simp only [v908891, Prod.mk.injEq] at e ⊢
    simp [w529637, w768344.w990048, w136914, e.1, e.2]
  have f' : w704569 E' (v908891 Y F') := by
    intro ω ω' e
    simp only [v908891, Prod.mk.injEq] at e
    simp [w745764, w768344.w990048, e.1, e.2]
  have w105903 : Indep E' (v908891 (w136914 Z) E₆) := hind.mono f' f₆
  have w893669 : Indep E₆ E' := (w105903.mono (w063112.w656511 _) (w063112.w240671 (w136914 Z) E₆)).symm
  refine ⟨E₆, E', w250976.2 ⟨u₆, u', w893669⟩, w105903, ?_, ?_⟩
  · refine (w768344.w353075 (B := fun ω => m * (q₁ / m) ≤ (Z ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [w529637, w768344.w762365 hlt]
      simp [w398963, w136914, ZMod.natCast_mod]
    · rw [w768344.w647084 w512847.1 (Nat.mul_div_le q₁ m)]
      have h1 : q₁ - m * (q₁ / m) < m := by
        have := Nat.mod_lt q₁ hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le
  · refine (w768344.w353075 (B := fun ω => m * (w073512 / m) ≤ (Y ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [w745764, w768344.w762365 hlt]
      simp [w398963, w136914, ZMod.natCast_mod]
    · rw [w768344.w647084 hY (Nat.mul_div_le w073512 m)]
      have h1 : w073512 - m * (w073512 / m) < m := by
        have := Nat.mod_lt w073512 hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < w073512 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w073512)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le

theorem w956275 {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → ZMod q₁} {Y : w131897 → ZMod w073512}
    (hXY : w369767 (v908891 X Y)) {m : ℕ} [NeZero m] {E₆ E' : w131897 → ZMod m} (v : ℕ) (w573381 : v ≤ 6) :
    v780494 (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ w398963 m (w136914 (v156606 X fun ω => (v : ℤ) * w136914 Y ω)) ω) ≤
      v780494 (fun ω => E₆ ω ≠ w398963 m (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) ω) +
        v780494 (fun ω => E' ω ≠ w398963 m (w136914 Y) ω) + 12 * (w073512 : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, -⟩ := w250976.1 hXY
  have hcast : ∀ (a : ZMod q₁) (y c : ℕ), a.val + c * y < q₁ →
      (a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁)).val = a.val + c * y := by
    intro a y c h
    have e : a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁) = ((a.val + c * y : ℕ) : ZMod q₁) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt h]
  have key : ∀ ω, E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ w398963 m (w136914 (v156606 X fun ω => (v : ℤ) * w136914 Y ω)) ω →
      (E₆ ω ≠ w398963 m (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) ω ∨ E' ω ≠ w398963 m (w136914 Y) ω) ∨
        q₁ - 6 * w073512 ≤ (X ω).val := by
    intro ω h
    by_contra hc
    simp only [not_or, ne_eq, not_not, not_le] at hc
    obtain ⟨⟨h₆, h'⟩, hlt⟩ := hc
    apply h
    have hy : (Y ω).val < w073512 := ZMod.val_lt _
    have hvy : v * (Y ω).val ≤ 6 * (Y ω).val := Nat.mul_le_mul_right _ w573381
    have hw : (X ω).val + 6 * (Y ω).val < q₁ := by omega
    have hwv : (X ω).val + v * (Y ω).val < q₁ := by omega
    have v6 : (v156606 X (fun ω => 6 * w136914 Y ω) ω).val = (X ω).val + 6 * (Y ω).val := by
      show (X ω + ((6 * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      simpa only [Nat.cast_ofNat] using hcast (X ω) (Y ω).val 6 hw
    have w340883 : (v156606 X (fun ω => (v : ℤ) * w136914 Y ω) ω).val = (X ω).val + v * (Y ω).val := by
      show (X ω + (((v : ℤ) * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      exact hcast (X ω) (Y ω).val v hwv
    rw [h₆, h']
    show (((v156606 X (fun ω => 6 * w136914 Y ω) ω).val : ℤ) : ZMod m) -
        ((6 - v : ℕ) : ZMod m) * (((Y ω).val : ℤ) : ZMod m) =
      (((v156606 X (fun ω => (v : ℤ) * w136914 Y ω) ω).val : ℤ) : ZMod m)
    rw [v6, w340883]
    push_cast [Nat.cast_sub w573381]
    ring
  have hW : v780494 (fun ω => q₁ - 6 * w073512 ≤ (X ω).val) ≤ 12 * (w073512 : ℝ) / q₁ := by
    rw [w768344.w647084 hX (Nat.sub_le q₁ (6 * w073512))]
    have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    rw [div_le_div_iff_of_pos_right hq]
    have h12 : q₁ - (q₁ - 6 * w073512) ≤ 12 * w073512 := by omega
    exact_mod_cast h12
  exact (w768344.w353075 key).trans ((w768344.w735269 _ _).trans
    (add_le_add (w768344.w735269 _ _) hW))

end w883580
