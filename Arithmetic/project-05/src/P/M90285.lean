module
public import P.M70993

@[expose] public section

noncomputable section
namespace w387988.w607049

namespace v963597
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : v963597 k r)

def w367199 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Fin Z.n → Z.K :=
  (t / Z.ξ b ^ e)⁻¹ • Z.w466165 (t / Z.ξ b ^ e)

def w958292 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (v : Fin Z.n → Z.K) (J : Fin Z.n → Fin g)
    (i₀ : Fin Z.n) : Z.K :=
  (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ v).det

open Classical in
def w360413 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (t : Z.K) (e : ℕ) (b : Fin (r + 1)) :
    Finset Z.K :=
  Finset.univ.image (fun I => Z.v015178 w I) ∪
    Finset.univ.image
      (fun p : (Fin Z.n → Fin g) × Fin Z.n => Z.w958292 w (Z.w367199 t e b) p.1 p.2)

end v963597

end w387988.w607049
