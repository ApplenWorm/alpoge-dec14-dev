import P.M32657
import P.M99945
set_option autoImplicit false

namespace w803620.w719281
open w740347.w196953.J

theorem rel (w102785 : w803620.w866873) (w824676 : w803620.w999701) (w107538 : w803620.w951829) : w803620.w243048 := by
  intro k F L _ _ _ _ _ _ _ _ σ τ _ _ _ _ z D D' e f f' hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have w412269 := v772921 f.tb f.dual f'.dual hF
  refine ⟨w412269, fun O o m g γ => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    have key : ∃ w : τ → L, (∀ i, w i ∈ O) ∧ O.valuation (w707046 D u) ≤ O.valuation (w707046 D' w) := by
      rcases w824676 F L f'.fg τ (z ∘ e) D' f' O o with a | ⟨w, i, w269440, un⟩
      · obtain ⟨w, hw, q⟩ := a (w707046 D u)
        exact ⟨w, hw, by rwa [one_mul, pow_one] at q⟩
      · refine ⟨w, (w102785 F L f'.fg τ O w i w269440).2.1, w152799 f.tb f'.tb f.dual w412269 hF O o.2 w w269440.1 (fun δ p q a ha => ?_) u hu⟩
        refine w107538 F L f'.fg τ O w i (δ.restrictScalars ℤ) w269440 un ?_ a trivial ha
        rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
        · exact p c
        · exact q j
    obtain ⟨w, hw, q⟩ := key
    exact ⟨w, hw, h.trans (mul_le_mul_right (pow_le_pow_left' q m) γ)⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨w392085 e z u, fun i => ?_, by rwa [w008743 f.dual w412269]⟩
    obtain ⟨x, rfl⟩ := (v874003 e).surjective i
    rw [w526765]
    rcases x with j | b
    · exact hu j
    · obtain ⟨c, hc⟩ := hF b.1 b.2
      show z b.1 ∈ O
      rw [← hc]
      exact o.2 c

end w803620.w719281
