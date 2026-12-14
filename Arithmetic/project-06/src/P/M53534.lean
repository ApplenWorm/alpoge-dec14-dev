import P.M44786
import P.M60333
import P.M71186
import P.M70657

noncomputable section
namespace w439130.w197636
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w121505 w439130.v875870 w439130.w056610 w439130.w534333

def w016402 : Prop := ∀ (g : ℕ) (k σ : Type) [Field k] [CharZero k] (θ : k) (Φ : MvPolynomial (Option σ) ℤ),
  let Ψ : MvPolynomial σ k := aeval (fun o : Option σ => o.elim (C θ) X) Φ
  (w536890 g fun _ : Unit => θ) → v992012 g Φ → Ψ ≠ 0 →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ v992012 ((g + 2) ^ 6) H ∧ Ψ ∣ map (Int.castRingHom k) H

def w243638 : Prop := v074912.w373506 → w016402
def w088241 : Prop := w874488.w794233 → w874488.w649720 → w874488.w230243 → w016402 →
  (∀ (P : Pair) (f : P.K), P.w248041 1 0 f → w287141 P 1 0 f) →
  ∀ A e err, w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) A e err →
    w616480 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6)
def w245246 : Prop := w110534 → ∀ e err, w662566 e err → w592649 e err
def w537194 : Prop := (∀ g j, w752950 g j ≤ w544595 g j) → w743597 → w953876

end w439130.w197636
