import P.M20782
import P.M13823

set_option autoImplicit false

open MvPolynomial

namespace w675311

theorem w220486 : w566127 → w202802 := by
  intro w537204 s N n d a b A E _ _ _ _ _ _ F mu
  obtain ⟨⟨e, -, he⟩, tb⟩ := w537204.w553143 s N d
  have w504903 : ∀ (L : Type) [Field L] (φ : A →+* L), w553143 d (map φ F) = w910061 φ (w553143 d F) := fun L _ φ => funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [he, w910061, coeff_map, coeff_map, he]
  have ms := (w537204.w547636 s N A F).2.2.2.2.2.1
  have dt : ∀ (L : Type) [Field L] (φ : A →+* L) I, (w141780 I (map φ F)).det = φ (w141780 I F).det := fun L _ φ I => by
    rw [(ms L φ).2.2.1, φ.map_det]
    rfl
  obtain ⟨u₁, n₁, h₁⟩ := w442963.v365672 F (fun π : Equiv.Perm (Fin (s + 1)) => Prod.map π id) fun π => Equiv.Perm.sign π
  obtain ⟨w188269, n₂, h₂⟩ := w442963.v301926 E (w553143 d F)
  obtain ⟨u₃, n₃, h₃⟩ := w537204.w295659 N n d a b A E _ (w553143 d F) (tb A F mu).1
  refine ⟨u₁ * w188269 * u₃, mul_ne_zero (mul_ne_zero n₁ n₂) n₃, fun L _ φ u0 h => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at u0
  have r := h.rank
  have c := h.nice
  rw [w504903] at r c
  refine ⟨h.pos, (map_ne_zero_iff _ (map_injective _ (IsFractionRing.injective A E))).2 fun z => h.ne (by rw [z, map_zero]),
    (ms E _).2.2.2.2 d mu, h₁ L φ u0.1.1 h.alt E _, ?_, ?_, h.trans.imp fun I hI => ?_⟩
  · rw [w504903]
    exact (h₂ L φ u0.1.2).trans r
  · rw [w504903]
    exact h₃ L φ u0.2 c
  · rw [dt] at hI ⊢
    exact (map_ne_zero_iff _ (IsFractionRing.injective A E)).2 fun z => hI (by rw [z, map_zero])

end w675311
