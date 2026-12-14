module
public import P.M15497

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

noncomputable def w225595 (a b d : ℝ) : GL (Fin 2) ℝ :=
  if h : a * d = 0 then 1 else mkOfDetNeZero !![a, b; 0, d] (by simpa [Matrix.det_fin_two] using h)

noncomputable def w529830 (M h l : ℕ) (g : SL(2, ℤ)) (G : ℍ → ℂ) : ℍ → ℂ :=
  (∑ j ∈ Finset.range l, G ∣[(2 : ℤ)] w225595 1 ((h * j : ℕ) : ℝ) l) +
    if l ∣ M then 0 else G ∣[(2 : ℤ)] ((g : GL (Fin 2) ℝ) * w225595 l 0 1)

def w029130 : Prop :=
  (∀ (M h l : ℕ) (G : ℍ → ℂ) (c : ℕ → ℂ), l.Prime → ¬ l ∣ h →
    (∀ τ : ℍ, HasSum (fun n : ℕ => c n * Function.Periodic.qParam 1 τ ^ n) (G τ)) →
    ∀ τ : ℍ, HasSum (fun n : ℕ => (c (l * n) + if l ∣ n ∧ ¬ l ∣ M then l * c (n / l) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (w529830 M h l 1 G τ)) ∧
  ∀ (G : ℍ → ℂ) (c d : ℕ → ℂ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => c n * Function.Periodic.qParam 1 τ ^ n) (G τ)) →
    (∀ τ : ℍ, HasSum (fun n : ℕ => d n * Function.Periodic.qParam 1 τ ^ n) (G τ)) → c = d

def w037310 : Prop :=
  ∀ (M h l l' : ℕ), 1 ≤ M → h ^ 3 ∣ M → l.Prime → ¬ l ∣ h → l * l' ≡ 1 [MOD h] →
    ∃ g ∈ Gamma0 M, ∀ F : ℍ → ℂ, (∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) → ∀ j k : ℕ,
      w529830 M h l g (F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j *
          (w851535 (M / h) : GL (Fin 2) ℝ) ^ k)) =
        w529830 M h l g F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * l) *
          (w851535 (M / h) : GL (Fin 2) ℝ) ^ (k * l'))

def w949227 : Prop :=
  ∀ (M h : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (x : ZMod h), 1 ≤ M →
    w669086 f a → w817407 a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h,
      ZMod.stdAddChar (-(j * x)) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] upperRightHom ((j.val : ℝ) / h))

def w635350 : Prop :=
  w029130 → w037310 → w949227 → w847448 → w800992

end w387988
