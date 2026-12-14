module
public import P.M72878

@[expose] public section

namespace w439130.v875870
open NumberField Module TopologicalSpace

def w597841 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ) (D : Fin p → V.v211053),
    K.w487496 → A.w898903 → (∀ i, (D i).w417471) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (w988597 w053395 : V.w793149) (w627752 : Fin p → V.w793149),
    K.w722998 w988597 → A.w722998 w053395 → (∀ i, (D i).w722998 (w627752 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.v294081 F, P.pt ∉ Z →
    ∀ (T : Finset (w877358 F)) (j : T → Fin p),
      w988597.v319926 P + (∑ w : T, (w627752 (j w) F P w - w.1.w370835)) / finrank k F ≤ w810027 k F + ε * w053395.v319926 P + C

def w970764 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ) (D : Fin p → V.v211053),
    K.w487496 → A.w898903 → (∀ i, (D i).w417471) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (w988597 w053395 : V.w793149) (w627752 : Fin p → V.w793149),
    K.w722998 w988597 → A.w722998 w053395 → (∀ i, (D i).w722998 (w627752 i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.v294081 F, P.pt ∉ Z →
    ∀ (T : Finset (w877358 F)) (j : T → Fin p),
      w988597.v319926 P + (∑ w : T, (w627752 (j w) F P w - w.1.w370835)) / finrank k F ≤
        ε * w053395.v319926 P + C * (1 + Real.log |(discr F : ℝ)|)

def w898902 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K D A : V.v211053),
    K.w487496 → D.w417471 → A.w898903 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (w877358 k)) (w988597 w627752 w053395 : V.w793149),
    K.w722998 w988597 → D.w722998 w627752 → A.w722998 w053395 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.v294081 F, P.pt ∉ Z →
    w988597.v319926 P + w627752.v231767 P S ≤ w810027 k F + ε * w053395.v319926 P + C

def w249937 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K D A : V.v211053),
    K.w487496 → D.w417471 → A.w898903 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (w877358 k)) (w988597 w627752 w053395 : V.w793149),
    K.w722998 w988597 → D.w722998 w627752 → A.w722998 w053395 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.v294081 F, P.pt ∉ Z →
    w988597.v319926 P + w627752.v319926 P ≤ w627752.w371612 P S + w810027 k F + ε * w053395.v319926 P + C

def w816512 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K D A : V.v211053),
    K.w487496 → D.w417471 → A.w898903 → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (w877358 F))
    (w988597 w627752 w053395 : V.w793149), K.w722998 w988597 → D.w722998 w627752 → A.w722998 w053395 →
  ∃ C : ℝ, ∀ P : V.v294081 F, P.pt ∉ Z →
    w988597.v319926 P + (∑ w ∈ S, w627752 F P w) / finrank k F ≤ ε * w053395.v319926 P + C

end w439130.v875870
