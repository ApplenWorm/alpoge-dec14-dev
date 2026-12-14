import P.M31453

noncomputable section
namespace w439130.v240138.w327514
open w563048.V IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K}

theorem w207665 (h : w472578) (hW : ∀ q : ℚ, (q : K) ∈ W) (b : v782116 L W) :
    w652623 W b.ring ∧ ∀ x, ¬ w492574 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) < 1) :=
  (h.basic K L W hW).2.2.2.1 b

theorem v241572 (h : w472578) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (hf : Transcendental K f)
    (c : w590459 W f) {x₀ x₁ : L} (h₀ : x₀ ∈ w169090 c.D) (h₁ : x₁ ∈ w169090 c.D) (m₀ : ∀ V ∈ w037300 W f, x₀ ∈ V.V)
    (m₁ : ∀ V ∈ w037300 W f, x₁ ∈ V.V) (w701320 : ∀ b : v782116 L W, b.1 ∈ w037300 W f →
      b.2.1 (b.1.v040221 x₀) = WithZero.exp (c.E b.1 b.2) ∨ b.2.1 (b.1.v040221 x₁) = WithZero.exp (c.E b.1 b.2))
    (U : ValuationSubring L) (hU : w652623 W U) (hm : ¬ w492574 K U f) :
    x₀ / c.t (v807956 W f U) ∈ v807956 W f U ∧ x₁ / c.t (v807956 W f U) ∈ v807956 W f U ∧
      ((x₀ / c.t (v807956 W f U))⁻¹ ∈ v807956 W f U ∨ (x₁ / c.t (v807956 W f U))⁻¹ ∈ v807956 W f U) := by
  obtain ⟨-, s2⟩ := (h.sections K L W hW f hf).1 c
  refine ⟨(s2 x₀ h₀ m₀).1 U hU hm, (s2 x₁ h₁ m₁).1 U hU hm, ?_⟩
  obtain ⟨b, hb1, hb⟩ := (h.w354023 K L W hW f hf U hU hm).1
  rw [← hb]
  obtain ⟨w674354, hB⟩ := w207665 h hW b
  have key : ∀ x, x ∈ w169090 c.D → (∀ V ∈ w037300 W f, x ∈ V.V) →
      b.2.1 (b.1.v040221 x) = WithZero.exp (c.E b.1 b.2) → (x / c.t (b.v807956 f))⁻¹ ∈ b.v807956 f := by
    intro x hx w382937 ex
    have mem : x / c.t (b.v807956 f) ∈ b.v807956 f := by rw [hb]; exact (s2 x hx w382937).1 U hU hm
    obtain ⟨-, -, w915672, w905775, -⟩ := (h.w868155 K L W hW f hf) b.ring w674354
    refine w905775 _ mem ?_
    have hu := c.unit b hb1
    have w185802 : b.1.v040221 (c.t (b.v807956 f)) ≠ 0 := b.1.w341591.2 hu
    have w326395 : b.2.1 (b.1.v040221 (c.t (b.v807956 f))) = WithZero.exp (c.E b.1 b.2) := by
      rw [b.2.w719894 w185802, c.closed b hb1]
    have r : b.1.v040221 (x / c.t (b.v807956 f)) = b.1.v040221 x / b.1.v040221 (c.t (b.v807956 f)) := b.1.w902229 (w382937 _ hb1) hu
    have v1 : b.2.1 (b.1.v040221 (x / c.t (b.v807956 f))) = 1 := by
      rw [r, map_div₀, ex, w326395, div_self WithZero.exp_ne_zero]
    have w015743 : ¬ b.ring.valuation (x / c.t (b.v807956 f)) < 1 := fun l => by
      have := ((hB _).2.2.1 l).2
      rw [v1] at this
      exact lt_irrefl _ this
    exact le_antisymm ((b.ring.valuation_le_one_iff _).2 (w915672 mem)) (not_lt.1 w015743)
  rcases w701320 b hb1 with e | e
  · exact .inl (key x₀ h₀ m₀ e)
  · exact .inr (key x₁ h₁ m₁ e)

theorem w533346 (h : w472578) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, w652623 W U → ¬ w492574 K U f → f' ∈ v807956 W f U ∨ f'⁻¹ ∈ v807956 W f U)
    (w573381 : ∀ V ∈ w037300 W f, w492574 K V.V f') : w037300 W f' = w037300 W f := by
  ext V
  refine ⟨fun hV => ?_, w573381 V⟩
  by_contra hn
  have w548892 := ((h.w868155 K L W hW f hf) V.V V.above).2.2.2.2.2.2.1 hn
  have nm : ∀ x ∈ v807956 W f V.V, ¬ w492574 K V.V x := fun x hx w978027 => by
    obtain ⟨a, -, ha⟩ := w548892 x hx
    exact not_le.2 ha (w978027.2 a)
  rcases hl V.V V.above hn with e | e
  · exact nm _ e hV
  · have := (h.closure K L W hW f' hf').2.2.1
    exact nm _ e (show V ∈ w037300 W f'⁻¹ by rw [this]; exact hV)

theorem w548729 (h : w472578) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, w652623 W U → ¬ w492574 K U f → f' ∈ v807956 W f U ∨ f'⁻¹ ∈ v807956 W f U)
    {U U' : ValuationSubring L} (hU : w652623 W U) (hm : ¬ w492574 K U f) (hU' : w652623 W U')
    (e : v807956 W f U = v807956 W f U') : v807956 W f' U = v807956 W f' U' :=
  (((h.w868155 K L W hW f hf) U hU).2.2.2.2.2.2.2.2 f' hf' (hl U hU hm)).2 U' hU' e

def transfer (h : w472578) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} {m : ℕ} {Q : Fin m → v921748 K L}
    (ν : w984841 W f Q) (hf' : Transcendental K f') (hc : w037300 W f' = w037300 W f)
    (hl : ∀ U, w652623 W U → ¬ w492574 K U f → f' ∈ v807956 W f U ∨ f'⁻¹ ∈ v807956 W f U) : w984841 W f' Q where
  N := ν.N
  w538610 := ν.w538610
  tr := hf'
  on b hb := hc ▸ ν.on b hb
  w256846 j := hc ▸ ν.w256846 j
  pair b hb := by
    obtain ⟨b', hb', ne, e⟩ := ν.pair b hb
    exact ⟨b', hb', ne, w548729 h hW ν.tr hf' hl (w207665 h hW b').1 ((w207665 h hW b').2 f).1
      (w207665 h hW b).1 e⟩
  off := ν.off
  inj := ν.inj
  centre j := w548729 h hW ν.tr hf' hl (w207665 h hW _).1 ((w207665 h hW _).2 f).1
    ((h.basic K L W hW).2.2.2.2 (Q j)).1 (ν.centre j)
  count := by rw [hc]; exact ν.count

end w439130.v240138.w327514
