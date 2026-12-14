import P.M06780
import P.M31842
import P.M23438
import P.M47104
import P.M00081

namespace w595962

open w807688

variable [Primcodable w340002]

theorem w411605.w648935 (field : w196296) {β : ℕ → ℕ} (h : w411605 β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → w937766 R b := by
  have covers := w741503 w700985 (h.w019748 hβ)
  obtain ⟨q, H, hq, hH, q₀, w253013⟩ := w012578 hβ w700985 w842965 covers
    (w936717 hβ (h.w350224 hβ)) w719430 w788670 w348252
  obtain ⟨B, hB, small⟩ := w764264 hβ (w445874 hβ h)
  exact w493371 field (D := fun n q => 4 ^ B n (q * q))
    (w823596.w686899.pow (.const 4) (hB.comp .fst (w823596.w686899.mul .snd .snd))) hH hq q₀ covers w247456 small.w572609 w253013

theorem w557236 (field : w196296) (h : w313156.v878938 ∨ w439130.w611278.w566884) (b : ℕ) :
    ∃ R, Computable R ∧ w937766 R b :=
  have ⟨_, _, h, level⟩ := w792528 h
  ((w301603 h level b).w648935 field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable w340002] in
theorem w629142 : w849003 := fun field => ⟨fun h => w557236 field (.inl h), fun h =>
  ((w090409 h).w648935 field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end w595962

theorem w523715.w629142 : w523715.w849003 :=
  w523715.w586261 w595962.w629142
