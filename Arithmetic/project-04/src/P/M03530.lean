import P.M18206
set_option autoImplicit false

namespace w258468.w242230.C
open w803620 w803620.w013702.v155653 w740347.w196953.J
theorem w556470 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} (lo : IsLocalHom φ) {a a' : L} {b b' : S}
    (h : w583508 φ a b) (h' : w583508 φ a' b') (n : b' ≠ 0) : w583508 φ (a / a') (b / b') := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', rfl⟩ := h'
  obtain ⟨v, e⟩ := (lo.1 _ n.isUnit).exists_right_inv
  have e1 : a / a' = a * v := by rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (congrArg Subtype.val e : a' * v = 1)]
  have e2 := congrArg φ e
  rw [map_mul, map_one] at e2
  rw [e1, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right e2, ← map_mul]
  exact ⟨mul_mem m v.2, rfl⟩
theorem v784864 {S τ : Type} [Field S] [Fintype τ] {v : τ → S} (n : ∀ i, v i ≠ 0) (γ : τ → ℕ) (g P J : S) {θ : S} (w010263 : θ ≠ 0) (r : ℕ) :
    g / (∏ i, v i) * ∏ i, v i = g ∧ g ^ r * P / (∏ i, v i ^ γ i) * (J / ∏ i, v i) / θ * θ = g ^ r * P / (∏ i, v i ^ (γ i + 1)) * J ∧
      g / (∏ i, v i) * J = g * (J / ∏ i, v i) := by
  refine ⟨div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => n i), ?_, by ring⟩
  simp only [div_mul_cancel₀ _ w010263, pow_succ, Finset.prod_mul_distrib]
  ring
variable (w840570 : w931621) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {u : σ → L} {E : σ → Derivation k L L}
  (f : w387038 u E) {U : ValuationSubring L} (d : w927134 k U) {Θ a b m : L} (w774703 : Θ ≠ 0) (w571971 : ∀ g, w588642 E U 1 g 1 → U.valuation g ≤ U.valuation Θ) {n r : ℕ}
  (H : ∀ β ≠ (0 : L), U.valuation a < U.valuation β ^ n ∨ U.valuation a ≤ U.valuation β ^ n ∧ w588642 E U 1 (b * Θ) (U.valuation β ^ r) →
    w588642 E U 1 m (U.valuation β))
include w840570 f d w774703 w571971
theorem w277002 {β : L} (w564077 : β ≠ 0) (h : w588642 E U 1 m (U.valuation β)) : U.valuation (m / Θ) ≤ U.valuation β := by
  have p := (Valuation.pos_iff U.valuation).2 w564077
  have := w571971 _ (((w840570 k L f.fg σ u E f U d).2.2 _ _ _ h).2.2 β⁻¹ 1 (by rw [map_inv₀, inv_mul_cancel₀ p.ne']))
  rw [map_mul, map_inv₀, inv_mul_le_iff₀ p] at this
  rwa [map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 w774703)]
include H
theorem w747348 {γ : U.ValueGroup} (w331914 : γ ≠ 0) (h : U.valuation a < γ ^ n) : U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have w564077 := (Valuation.ne_zero_iff _).1 w331914
  exact w277002 w840570 f d w774703 w571971 w564077 (H β w564077 (.inl h))
theorem w583709 (w824676 : w999701) (n0 : 0 < n) {γ : U.ValueGroup} (w331914 : γ ≠ 0) (h : U.valuation a ≤ γ ^ n) (h' : U.valuation b ≤ γ ^ r) :
    U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have w564077 := (Valuation.ne_zero_iff _).1 w331914
  obtain ⟨-, w456038, w475049⟩ := w840570 k L f.fg σ u E f U d
  by_cases c : w588642 E U 1 Θ 1
  · exact w277002 w840570 f d w774703 w571971 w564077 (H β w564077 (.inr ⟨h, (w475049 _ _ _ c).2.2 b _ (by rwa [mul_one])⟩))
  obtain ⟨z, i, w269440, un⟩ := (w824676 k L f.fg σ u E f U d).resolve_left fun x => c (x Θ)
  have p := (Valuation.pos_iff U.valuation).2 un.1
  have q := (Valuation.pos_iff U.valuation).2 w774703
  have t := H (β / z i) (div_ne_zero w564077 un.1) (.inl (h.trans_lt (pow_lt_pow_left₀ (by
    rw [map_div₀, lt_div_iff₀ p]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 w331914) un.2.1) zero_le n0.ne')))
  rw [w456038 z i _ _ _ w269440 un, pow_one] at c t
  rw [one_mul, not_le] at c
  have s := un.2.2 (w707046 E z / Θ) (by rwa [map_div₀, div_lt_one₀ q])
  rw [map_div₀, div_le_iff₀ q] at s
  rw [map_div₀, div_le_iff₀ q]
  refine (t.trans (mul_le_mul_right s _)).trans_eq ?_
  rw [map_div₀, ← mul_assoc, div_mul_cancel₀ _ p.ne']
end w258468.w242230.C
