import P.M18682

set_option autoImplicit false

namespace w056784
open w228282

def w054713 (k g : ℕ) (P : ℕ → Prop) : Prop := ∀ M, v080436 k g M → P M
def w541745 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), v974137 g r M 𝔲 → Prop) : Prop :=
  ∀ g, w054713 k g fun M => ∀ r 𝔲 D, P g r M 𝔲 D

variable {k g : ℕ} {P Q : ℕ → Prop}
theorem w054713.v873474 (h : w054713 k g P) (h' : w054713 k g Q) : w054713 k g fun M => P M ∧ Q M := fun M l => ⟨h M l, h' M l⟩
theorem w054713.mono (h : w054713 k g P) (h' : ∀ M, 0 < M → P M → Q M) : w054713 k g Q := fun M l => h' M l.1 (h M l)
theorem w054713.up (h : w054713 k g P) : w054713 (k + 1) g P := fun M l => h M (l.mono (Nat.le_succ k) le_rfl)
theorem w054713.v863677 (h : w054713 k (g + g) P) : w054713 (k + 1) g P := fun M l => h M l.v863677

end w056784

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open w056784 (w054713 w541745)

def w928204 (w568087 : ℕ) : Prop := ∀ g, w054713 w568087 g fun M => ∃ c 𝒯, w767388 g M c 𝒯

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w056784 (w054713 w541745)

def w676879 (w568087 : ℕ) : Prop := ∀ g, w054713 w568087 g fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (v974137 g r M 𝔲)

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w056784 (w054713 w541745)

def w824166 (w568087 : ℕ) : Prop := w541745 w568087 fun g r M 𝔲 D => F.Spec (w982834 g r) D.θ D.w060384 D.v657442 D.w632472 (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, w668408 𝔥 T → v482476 g 𝔲 ≤ 𝔥 →
    F.dim (w982834 g r) D.w357546 (w059429 (w457624 g r M) (v460018 𝔥 T)) + Module.finrank ℚ 𝔲 = w457948 𝔥 T

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open w056784 (w054713 w541745)

def w977105 (w568087 : ℕ) : Prop := ∀ g, w054713 w568087 g fun M => ∀ r (𝔮 𝔟 w271382 : Lie (g + r)) w200115 (a a' : w300491 (g + r)), v811615 𝔮 𝔟 w271382 w200115 → w668408 𝔮 a →
  a' ∈ v460018 𝔟 a → w668408 w271382 a' →
    (∀ 𝔲 (D : v974137 g r M 𝔲) (D₁ : v974137 g r M w200115), v482476 g 𝔲 ≤ 𝔟 → w854883 F.w340002 (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (w247873 g r M × w247873 g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.w340002) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ w982834 g r, ∀ p' ∈ w982834 g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ w457624 g r M, ∃ γ' ∈ w457624 g r M, w668408 𝔮 (v089970 γ.1 p) ∧ w668408 w271382 (v089970 γ'.1 p') ∧ v089970 γ'.1 p' ∈ v460018 𝔟 (v089970 γ.1 p)

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w056784 (w054713 w541745)

def w039645 (w568087 : ℕ) : Prop := ∀ g, w054713 w568087 g fun M => ∀ r (T : ℂ → w300491 (g + r)) (c₀ : w247873 g r M), w481202 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, w496948 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ v460018 𝔩 (T 0)) ∧
    ∀ a b, w890648 a (w536605 T) → w890648 b (fun t => F.v343061 (co M) c₀ (T t)) → w457948 𝔩 (T 0) + 1 ≤ a + b

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w056784 (w054713 w541745)

def w646438 (w568087 : ℕ) : Prop := ∀ g, w054713 w568087 g fun M => ∀ r (W : Set (w300491 (g + r))), F.w989219 (w982834 g r) (F.w357546 (co M)) W →
  ∃ (B : Set (w300491 (g + r))) (h : w300491 (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.w357546 (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ w059429 (w457624 g r M) B) ∧
    (∀ T ∈ B, w496948 𝔩 T ∧ B ⊆ v460018 𝔩 T ∧ ∀ w431854, B ⊆ v460018 w431854 T → 𝔩 ≤ w431854) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → w467740 (g + r)),
      (∀ i, γ i ∈ w457624 g r M ∧ ∀ T ∈ B, v089970 (γ i).1 T ∈ B) ∧ ∀ Y, w155687 Y →
        A * Y - Y * A = ∑ i, c i • (v886128 (γ i).1 * Y * v886128 (γ i)⁻¹.1 - Y)

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open w056784 (w054713 w541745)

def w714570 (w568087 : ℕ) : Prop := w541745 w568087 fun g r M 𝔲 D => ∀ V (Z : w380327 g r M 𝔲) (T : ℂ → w300491 (g + r)), F.v556251 (w982834 g r) D.w357546 V →
  w481202 T → T 0 ∈ Z.v129527 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, w496948 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ v460018 𝔩 (T 0)) →
    w890648 (1 + w457948 (𝔩 ⊓ w240665 𝔲 (T 0)) (T 0)) (w536605 T)) → D.v383889 V (T 0)

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open w056784 (w054713 w541745)

def w018208 (w568087 : ℕ) : Prop := w541745 w568087 fun g r _ _ D => ∀ V, F.v556251 (w982834 g r) D.w357546 V → ∀ p ∈ w982834 g r,
  (∀ p' ∈ w982834 g r, w478944 (D.θ p) (D.θ p') → D.v657442 p' = D.v657442 p ∧ (D.v383889 V p' → D.v383889 V p)) ∧
  ∀ γ, w419489 γ → F.v556251 (w982834 g r) D.w357546 (v089970 γ.1 '' V) ∧ D.v657442 (v089970 γ.1 p) = v089970 γ.1 '' D.v657442 p ∧
    (D.v383889 (v089970 γ.1 '' V) (v089970 γ.1 p) → D.v383889 V p)

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w056784 (w054713 w541745)

def w302155 (w568087 : ℕ) : Prop := w541745 w568087 fun g r _ 𝔲 D => ∀ V (T : ℂ → w300491 (g + r)), F.v556251 (w982834 g r) D.w357546 V → w481202 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → w890648 1 (w536605 T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ v460018 (v482476 g 𝔲) (T 0)) → D.v383889 V (T 0)

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField Filter Topology IsDedekindDomain
open Real (posLog)
variable {g : ℕ}
open w056784 (w054713 w541745)

def w283121 (w568087 : ℕ) : Prop := w541745 w568087 fun g r M 𝔲 D => (∀ T ∈ w982834 g r, ∀ (k : w870640) (e : w247873 g r M → ℤ), w882505 M ∈ k →
    (∀ i, w022064 (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (w693447 S) = 0) →
      ∏ j, w228282.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ w982834 g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (w693447 S) = 0

end w228282.w642562
end
end

