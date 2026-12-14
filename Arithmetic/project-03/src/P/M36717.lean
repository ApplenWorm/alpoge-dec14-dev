module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w703637
open Module Polynomial IntermediateField
open scoped NNReal

variable {F : Type} [Field F]

abbrev w507421 (v : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField v.valuationSubring

def w915798 (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) : w507421 v :=
  IsLocalRing.residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩

def w308735 : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (g : ℕ)
  (t : Fin g → κ) (D : Fin g → Derivation ℤ κ κ), (∀ i j, D i (t j) = if i = j then 1 else 0) →
  Subfield.closure (Set.range (fun y : κ => y ^ p) ∪ Set.range t) = ⊤ →
  ∀ x, (∀ j, D j x = 0) → ∃ y, y ^ p = x

def w351438 : Prop := w061316 → w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : w167902 s v T), Subfield.closure (Set.range (fun y : w507421 v => y ^ s.p) ∪
    Set.range fun i => w915798 v (T i) (h.frame.mem i)) = ⊤

def w798147 : Prop := w135282 → w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : w012146 v T), w399005 s v → ∃ D : Fin g → Derivation ℤ (w507421 v) (w507421 v),
    (∀ i j, D i (w915798 v (T j) (h.mem j)) = if i = j then 1 else 0) ∧
    ∀ (f : F) (hf : v f ≤ 1) (a : Fin g → F) (ha : ∀ j, v (a j) ≤ 1),
      KaehlerDifferential.D w687479 F f = ∑ j, a j • KaehlerDifferential.D w687479 F (T j) →
        ∀ j, D j (w915798 v f hf) = w915798 v (a j) (ha j)

end w439130.w611278.Dual.w703637
