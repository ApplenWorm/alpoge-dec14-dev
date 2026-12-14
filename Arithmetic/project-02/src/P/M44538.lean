import P.M94421

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

namespace w778584
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem mul (h : v230335 q f a) (h' : v230335 q g b) : v230335 q (f * g) (a * b) := w117419 q h h'

theorem pow (h : v230335 q f a) (m : ℕ) : v230335 q (f ^ m) (a ^ m) := w580562 q h m

theorem v308409 (h : v230335 q f a) (h' : a ≠ 0) : v230335 q f⁻¹ a⁻¹ := w657987 q w519636.w253152 h h'

theorem v633342 (h : v230335 q f a) (h' : v230335 q g b) (e : f = g) : a = b :=
  w232547 q w519636.w253152 h (e ▸ h')

theorem v509008 (h : v230335 q f a) : f ∈ w461946 (v586620 q) := w214655 q h

theorem ex (h : f ∈ w461946 (v586620 q)) : ∃ a, v230335 q f a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, a, rfl, rfl⟩

theorem v050325 (h : v230335 q f a) : a ≠ 0 ↔ w784698 (v586620 q) f := by
  obtain ⟨φ, hφ, w018247⟩ := (w519636.w253152 X L q).1
  obtain ⟨m, rfl⟩ := (hφ _ _).1 h
  exact w018247 _

theorem v761929 {n : ℕ} {s : Fin n → X.functionField} {u : X.functionField} (h : w012146 (v586620 q) s u) :
    ∃ a : Fin n → L, (∀ i, v230335 q (u * s i) (a i)) ∧ ∃ i, a i ≠ 0 := by
  choose a ha using fun i => ex (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨a, ha, i, (v050325 (ha i)).2 hi⟩

end w778584
end w439130.v240138.w478512
