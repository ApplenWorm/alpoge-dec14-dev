import P.M21329

noncomputable section
namespace w439130.V.w121505
open NumberField Module TopologicalSpace w439130.v875870
open w351061 (w719260)

def w333433 (G : ℕ → ℕ) (n β : ℕ) : ℕ := n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β))

def w752950 (g j : ℕ) : ℕ := w719260 3 (10 ^ 15 * (w333433 (v817492.w522146 0)^[9] g (w456168 g j) + 1) ^ 5) +
  (w719260 3 (w353121 g 3) + w719260 4 (w353121 g 4) + 1)

def w743597 : Prop := w662566 (fun g j _ => w752950 g j) fun g j d L =>
  w752950 g j * (d * (1 + Real.log d) ^ w752950 g j + L)

def w389178 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ) (D : Fin p → V.v211053),
    K.w487496 → A.w898903 → (∀ i, (D i).w417471) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (w988597 w053395 : V.w793149) (w627752 : Fin p → V.w793149),
    K.w722998 w988597 → A.w722998 w053395 → (∀ i, (D i).w722998 (w627752 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ Z →
    ∀ (T : Finset (w877358 F)) (j : T → Fin p),
      w988597.v319926 P + (∑ w : T, (w627752 (j w) F P w - w.1.w370835)) / finrank k F ≤ ε * w053395.v319926 P +
        C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

def w794759 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K D A : V.v211053),
    K.w487496 → D.w417471 → A.w898903 → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (S : Finset (w877358 k)) (w988597 w627752 w053395 : V.w793149),
    K.w722998 w988597 → D.w722998 w627752 → A.w722998 w053395 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ Z →
    w988597.v319926 P + w627752.v319926 P ≤ w627752.w371612 P S + ε * w053395.v319926 P +
      C * Real.log (2 * finrank ℚ F) ^ B * (1 + Real.log |(discr F : ℝ)| / finrank ℚ F)

end w439130.V.w121505
