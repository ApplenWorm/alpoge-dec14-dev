import P.M74670

noncomputable section
namespace w439130.v240138.w327514
open w563048.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [w523590 k F]
variable {E : w385141 k F} {y₀ y₁ : F}

theorem w602643 (w253539 : y₀ ≠ 0) (w701320 : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P))
    (hE : 0 < E.degree) : Transcendental k (y₁ / y₀) := by
  rw [w148549]
  rintro ⟨c, hc⟩
  have e : y₁ = algebraMap k F c * y₀ := by rw [hc, div_mul_cancel₀ _ w253539]
  have h : ∀ P : v921748 k F, P.1 y₀ = WithZero.exp (E P) := fun P => by
    rcases w701320 P with h | h
    · exact h
    · rcases eq_or_ne c 0 with rfl | c0
      · simp only [e, map_zero, zero_mul] at h; exact absurd h.symm WithZero.exp_ne_zero
      · rwa [e, map_mul, P.2.2 c c0, one_mul] at h
  have d : w269440 k y₀ = -E := Finsupp.ext fun P => by rw [w042603, w077304 (h P), Finsupp.neg_apply]
  have := w559978 (k := k) y₀
  rw [d, map_neg] at this
  omega

omit [IsAlgClosed k] [w523590 k F] in
theorem w108053 (w253539 : y₀ ≠ 0) (a : k) : y₁ - a • y₀ = y₀ * (y₁ / y₀ - algebraMap k F a) := by
  rw [Algebra.smul_def]; field_simp

theorem w143593 (hy₀ : y₀ ∈ w169090 E) {P : v921748 k F} (h : P.1 y₀ ≠ WithZero.exp (E P))
    (h1 : P.1 y₁ = WithZero.exp (E P)) (a : k) : P.1 (y₁ - a • y₀) = WithZero.exp (E P) := by
  rw [← h1]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [sub_sub_cancel_left, Valuation.map_neg, Algebra.smul_def, map_mul, h1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (w425345 P a)) (lt_of_le_of_ne (w459524.1 hy₀ P) h)

theorem w687568 (hy₀ : y₀ ∈ w169090 E) (w253539 : y₀ ≠ 0)
    (w701320 : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) (hg : Transcendental k (y₁ / y₀))
    {a : k} (w537118 : ∀ P : v921748 k F, P.1 (y₁ / y₀ - algebraMap k F a) < 1 → P.v121985 (y₁ / y₀ - algebraMap k F a) = 1)
    (P : v921748 k F) : P.v121985 (y₁ - a • y₀) + E P ≤ 1 := by
  have ga : y₁ / y₀ - algebraMap k F a ≠ 0 := fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  by_cases h : P.1 y₀ = WithZero.exp (E P)
  · rw [w108053 w253539, P.v232594 w253539 ga, w077304 h]
    by_cases h' : P.1 (y₁ / y₀ - algebraMap k F a) < 1
    · rw [w537118 P h']; omega
    · have := (P.v456744 ga).not.2 h'; omega
  · rw [w077304 (w143593 hy₀ h ((w701320 P).resolve_left h) a)]; omega

theorem w173727 (hy₀ : y₀ ∈ w169090 E) (hy₁ : y₁ ∈ w169090 E) (w253539 : y₀ ≠ 0)
    (w701320 : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) {α β : k} (hαβ : α ≠ β)
    (P : v921748 k F) : P.1 (y₁ - α • y₀) = WithZero.exp (E P) ∨ P.1 (y₁ - β • y₀) = WithZero.exp (E P) := by
  by_cases h : P.1 y₀ = WithZero.exp (E P)
  · have g1 : P.1 (y₁ / y₀) ≤ 1 := by
      rw [map_div₀, h, div_le_one₀ WithZero.exp_pos]; exact w459524.1 hy₁ P
    have w247127 : ∀ a : k, P.1 (y₁ / y₀ - algebraMap k F a) ≤ 1 := fun a => Valuation.map_sub_le _ g1 (w425345 P a)
    rw [w108053 w253539, w108053 w253539, map_mul, map_mul, h]
    by_contra c
    simp only [not_or] at c
    have l : ∀ a : k, P.1 (y₁ / y₀ - algebraMap k F a) ≠ 1 → P.1 (y₁ / y₀ - algebraMap k F a) < 1 :=
      fun a h' => lt_of_le_of_ne (w247127 a) h'
    have lα := l α fun e => c.1 (by rw [e, mul_one])
    have w977926 := l β fun e => c.2 (by rw [e, mul_one])
    have := Valuation.map_sub_lt _ w977926 lα
    rw [sub_sub_sub_cancel_left, ← map_sub, P.2.2 _ (sub_ne_zero.2 hαβ)] at this
    exact lt_irrefl _ this
  · exact .inl (w143593 hy₀ h ((w701320 P).resolve_left h) α)

section w515110
variable {P : v921748 k F} {τ : F} (hτ : P.1 τ = WithZero.exp (E P))
  (j₀ : P.1 (y₀ - τ) ≤ WithZero.exp (E P - 2)) (j₁ : P.1 (y₁ - τ * (1 + P.u)) ≤ WithZero.exp (E P - 2))
include hτ j₀ j₁

omit [IsAlgClosed k] [w523590 k F] in
theorem w689987 (a : k) : P.1 (y₁ - a • y₀ - algebraMap k F (1 - a) * τ) ≤ WithZero.exp (E P - 1) := by
  have le : WithZero.exp (E P - 2) ≤ WithZero.exp (E P - 1) := WithZero.exp_le_exp.2 (by omega)
  rw [show y₁ - a • y₀ - algebraMap k F (1 - a) * τ = (y₁ - τ * (1 + P.u)) - a • (y₀ - τ) + τ * P.u by
    simp only [Algebra.smul_def, map_sub, map_one]; ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ (j₁.trans le) ?_) ?_
  · rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (w425345 P a)).trans (j₀.trans le)
  · rw [map_mul, hτ, P.w622521.1, ← WithZero.exp_add]; exact le_of_eq (congrArg WithZero.exp (by omega))

theorem w747458 {a : k} (ha : a ≠ 1) : P.1 (y₁ - a • y₀) = WithZero.exp (E P) := by
  have e : P.1 (algebraMap k F (1 - a) * τ) = WithZero.exp (E P) := by
    rw [map_mul, P.2.2 _ (sub_ne_zero.2 ha.symm), one_mul, hτ]
  rw [← e]
  exact Valuation.map_eq_of_sub_lt _ ((w689987 hτ j₀ j₁ a).trans_lt
    (by rw [e]; exact WithZero.exp_lt_exp.2 (by omega)))

omit [w523590 k F] in
theorem w361121 (a : k) : P.ev ((y₁ - a • y₀) / τ) = 1 - a := by
  have w416359 : τ ≠ 0 := w341990 hτ
  refine P.w362701 ?_
  rw [show (y₁ - a • y₀) / τ - algebraMap k F (1 - a) = (y₁ - a • y₀ - algebraMap k F (1 - a) * τ) / τ by
    field_simp, map_div₀, hτ, div_lt_one₀ WithZero.exp_pos]
  exact (w689987 hτ j₀ j₁ a).trans_lt (WithZero.exp_lt_exp.2 (by omega))

omit [IsAlgClosed k] [w523590 k F] in
theorem w696535 : P.1 (y₁ - y₀) = WithZero.exp (E P - 1) := by
  have e : P.1 (τ * P.u) = WithZero.exp (E P - 1) := by
    rw [map_mul, hτ, P.w622521.1, ← WithZero.exp_add]; exact congrArg WithZero.exp (by omega)
  rw [← e]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [show y₁ - y₀ - τ * P.u = (y₁ - τ * (1 + P.u)) - (y₀ - τ) by ring, e]
  exact (Valuation.map_sub_le _ j₁ j₀).trans_lt (WithZero.exp_lt_exp.2 (by omega))

theorem w868269 {α β : k} (hα : α ≠ 1) (hαβ : α ≠ β) :
    P.v121985 ((y₁ - β • y₀) / (y₁ - α • y₀) - algebraMap k F ((1 - β) / (1 - α))) = 1 := by
  have z0 : y₁ - α • y₀ ≠ 0 := w341990 (w747458 hτ j₀ j₁ hα)
  have hc : (1 - β) / (1 - α) * (1 - α) = 1 - β := div_mul_cancel₀ _ (sub_ne_zero.2 hα.symm)
  have hc' : algebraMap k F ((1 - β) / (1 - α)) * (1 - algebraMap k F α) = 1 - algebraMap k F β := by
    rw [← map_one (algebraMap k F), ← map_sub, ← map_sub, ← map_mul, hc]
  have c1 : (1 : k) - (1 - β) / (1 - α) ≠ 0 := by
    intro h
    rw [sub_eq_zero, eq_div_iff (sub_ne_zero.2 hα.symm), one_mul] at h
    exact hαβ (sub_right_injective h)
  rw [show (y₁ - β • y₀) / (y₁ - α • y₀) - algebraMap k F ((1 - β) / (1 - α)) =
      algebraMap k F (1 - (1 - β) / (1 - α)) * (y₁ - y₀) / (y₁ - α • y₀) by
    rw [eq_div_iff z0, sub_mul, div_mul_cancel₀ _ z0]
    simp only [Algebra.smul_def, map_sub, map_one]
    linear_combination (-y₀) * hc']
  have v : P.1 (algebraMap k F (1 - (1 - β) / (1 - α)) * (y₁ - y₀) / (y₁ - α • y₀)) = WithZero.exp (-1) := by
    rw [map_div₀, map_mul, P.2.2 _ c1, one_mul, w696535 hτ j₀ j₁, w747458 hτ j₀ j₁ hα, ← WithZero.exp_sub]
    exact congrArg WithZero.exp (by omega)
  rw [w077304 v, neg_neg]

end w515110

end w439130.v240138.w327514
