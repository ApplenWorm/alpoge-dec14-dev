import P.M31453

namespace w439130.v240138.w749911
open w563048.V IsLocalRing Module
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → v921748 K L}
  {d : Derivation K L L} {C : w385141 K L} {f η : L}

variable (W Q d C f η) in
structure w759782 : Prop where
  w050328 : ∃ ν : w984841 W f Q, ν.w021741 ∧
    ∀ V ∈ w037300 W f, 2 * V.g - 1 + ν.v259673 V ≤ (w269440 (ResidueField W) (V.v040221 f))⁻.degree
  ne : η ≠ 0
  div : w269440 K η + 16 • (C + ∑ j, v749107 (Q j)) = 2 • (w269440 K f)⁻
  unit : ∀ V ∈ w037300 W f, V.V.valuation (η / d f ^ 16) = 1

theorem v093008 {U : ValuationSubring L} {x : L} (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have := (U.valuation_le_one_iff _).2 h'
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h0)] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 h) this

theorem w802130 {U : ValuationSubring L} {x : L} (h : w492574 K U x) : U.valuation x = 1 :=
  le_antisymm ((U.valuation_le_one_iff _).2 h.1) (by simpa using h.2 0)

theorem w202068 {f' : L} {ν : w984841 W f Q} {ν' : w984841 W f' Q} (h : ν'.N = ν.N) (h' : ν'.w538610 = ν.w538610)
    (V : v005280 L W) : ν'.v259673 V = ν.v259673 V ∧ ν'.w156835 V = ν.w156835 V := by
  simp only [w984841.w156835, w984841.v259673, h, h', and_self]

variable [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w502388) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem w020195 (hd : d ≠ 0) (V : v005280 L W) {x y : L} (hx : w492574 K V.V x) (hy : w492574 K V.V y) :
    V.V.valuation (d x / d y) = 1 := by
  obtain ⟨x0, -, _, -, a⟩ := h.derive K L W hW d hd V x hx
  obtain ⟨w253539, -, _, -, b⟩ := h.derive K L W hW d hd V y hy
  exact v093008 (div_ne_zero x0 w253539) (b x hx.1).1 (by rw [inv_div]; exact (a y hy.1).1)

theorem w986700 (hQ : Function.Injective Q) (hg : 2 < 2 * w236986 K L + m) :
    ∃ (f : L) (ν : w984841 W f Q), ν.v776336 := by
  obtain ⟨f, ⟨ν⟩⟩ := h.w720725 K L W hW m Q hQ
  induction e : (w037300 W f).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases c : ν.v776336
    · exact ⟨f, ν, c⟩
    · obtain ⟨f', ⟨ν'⟩, lt⟩ := h.contract K L W hW f m Q ν hg c
      exact ih _ (e ▸ lt) f' ν' rfl

theorem w440322 (ν : w984841 W f Q) (hν : ν.v776336) : ∃ (f : L) (ν : w984841 W f Q), ν.v776336 ∧ ν.w021741 := by
  obtain ⟨-, ⟨c, -, -, hc⟩, w731930⟩ := h.sections K L W hW f ν.tr
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨n, hn⟩ := ((h.closure K L W hW f ν.tr).1.image fun V => 2 * V.g + 2 * ν.w156835 V + 2).bddAbove
  obtain ⟨c', -, -, hc'⟩ := w731930 c c |n|
  obtain ⟨_, f', ν', -, e, e₁, e₂, t, -⟩ := h.w482381 K L W hW f m Q ν c' fun V hf => by
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    have := w275895 tr
    have p : (1 : ℤ) ≤ (c.E V).degree := by
      rw [hc V hf, w674317 tr]; exact_mod_cast finrank_pos
    have := hn ⟨V, hf, rfl⟩
    rw [hc', map_add, map_zsmul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left p (abs_nonneg n)
    have := le_abs_self n
    dsimp only at *
    omega
  exact ⟨f', ν', fun V hf => by rw [(w202068 e₁ e₂ V).2]; exact hν V (e ▸ hf), t⟩

theorem w327372 (hd : d ≠ 0) (hC : w714403 d C) (ν : w984841 W f Q) (hν : ν.v776336) (ht : ν.w021741) :
    ∃ f η, w759782 W Q d C f η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.w961102 K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ w037300 W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.w156835 V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.w482381 K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, w846249⟩ := (h.closure K L W hW f ν.tr).2.1
  have w512593 : η ≠ 0 := fun z => by simpa [z] using (hV V₀ w846249).1
  have d0 := w823926 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, ⟨ν', t, fun V hf => ?_⟩, by simp [w512593, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.v259673 V ≤ ν.w156835 V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (w202068 e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, w837436 (mul_ne_zero w512593 w512593) (pow_ne_zero _ d0), w837436 w512593 w512593, ← zpow_natCast, w282975]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, w020195 h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem w759782.v308409 (hd : d ≠ 0) (hC : w714403 d C) (H : w759782 W Q d C f η) : w759782 W Q d C f⁻¹ (η * f ^ 2) := by
  obtain ⟨ν, t, deg⟩ := H.w050328
  obtain ⟨⟨ν', e₁, e₂, t'⟩, -⟩ := h.w961102 K L W hW f m Q ν t d C hd hC
  have e := (h.closure K L W hW f ν.tr).2.2.1
  have w085608 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  refine ⟨⟨ν', t', fun V hf => ?_⟩, mul_ne_zero H.ne (pow_ne_zero _ w085608), ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    rw [(w202068 e₁ e₂ V).1, V.w675989 (w802130 hf), ← zpow_neg_one, w282975, neg_one_zsmul, negPart_neg,
      w978816 tr, ← w674317 tr]
    exact deg V hf
  · rw [w837436 H.ne (pow_ne_zero _ w085608), add_right_comm, H.div, ← zpow_neg_one, ← zpow_natCast, w282975, w282975,
      neg_one_zsmul, negPart_neg, eq_add_of_sub_eq (posPart_sub_negPart (w269440 K f))]
    module
  · have hf' : V ∈ w037300 W f := e ▸ hf
    have d0 := w823926 hd ν.tr
    have : η * f ^ 2 / d f⁻¹ ^ 16 = η / d f ^ 16 * f ^ 2 * (d f / d f⁻¹) ^ 16 := by
      rw [div_pow]; field_simp
    rw [this, map_mul, map_mul, map_pow, map_pow, H.unit V hf', w802130 hf', w020195 h hW hd V hf' hf]
    simp

end w439130.v240138.w749911
