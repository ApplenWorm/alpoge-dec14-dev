module
public import P.M33429

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace v963597

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : v963597 k r) {w316707 : Type}
  {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}

def v455516 (ω : w352902 ρ) (I₀ I : Fin Z.n → Fin ω.g) : Z.K :=
  Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I / Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I₀

end v963597

def w078076 {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F)
    (f : MvPowerSeries T F) : Prop :=
  ∃ G H : MvPolynomial ι F, eval x H ≠ 0 ∧ f * aeval w H = aeval w G

section Series

variable {k : Type} [Field k] {r : ℕ} {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}
  (ω : w352902 ρ) (o : Fin (r + 1)) {ι T F : Type} [Field F] [Algebra k F]
  (w : ι → MvPowerSeries T F) (w972207 : Fin (r + 1) → ι)

def w639837 (a : Fin ω.g) (t : T) : MvPowerSeries T F :=
  ∑ l, aeval (fun l => w (w972207 l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (w972207 l))

def w030988 {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  (Matrix.of fun i j => w639837 ω o w w972207 (I i) (ν j)).det

def w094978 {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  w030988 ω o w w972207 ν I * (w030988 ω o w w972207 ν I₀)⁻¹

end Series

end w387988.w607049
