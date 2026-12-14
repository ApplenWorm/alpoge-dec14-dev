module
public import P.M37522
public import P.M90285

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def w577855 {k : Type} [Field k] [NumberField k] (Z : v963597 k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) : Fin ω.g → Fin Z.n → Z.K :=
  fun a i => Z.v489398 ω a (Z.D i)

def w245940 {k : Type} [Field k] [NumberField k] (Z : v963597 k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (t : Z.K) (e : ℕ) {F : Type} [Field F]
    (φ : w439130.V.v294081 Z.K F) (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) : ℝ :=
  ⨆ f : Z.w360413 (w577855 Z ω) t e b, v (φ.val f)

def w105166 {k : Type} [Field k] [NumberField k] (Z : v963597 k r) (w : w421540 r B → Z.K)
    {F : Type} [Field F] (φ : w439130.V.v294081 Z.K F) (I : Fin Z.n → w421540 r B) : F :=
  (Matrix.of fun j t => φ.val (Z.D j (w (I t))) / φ.val (w (I t))).det

def w285690 (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[10] m

def w108317 (G : ℕ → ℕ) (m d : ℕ) : ℕ := 2 * G (G^[12] m + d)

end w618655

end w387988.w607049
