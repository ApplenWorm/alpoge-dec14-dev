module
public import P.M62184
public import P.M25699

@[expose] public section

namespace w439130.w966260.v534810
open w439130.w966260.Core w439130.w966260.w930355

def w315431 (size : ℕ → ℕ) : Prop :=
  ∀ (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ), w537669 w927159 w668957 → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, w927159 (size b) ≤ G b) →
    w811703 d G fun b m => 2 * w509768 size w668957 b m

theorem w916216 {w927159 size G : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} (hV : w537669 w927159 w668957) (hF : w315431 size)
    (hS : w095991) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, w927159 (size b) ≤ G b)
    (hD : w393822 G) (w512847 : w558775 G) (hH : w757616 G) (hA : w344966 G) (hP : w551459)
    (hX : w331583) (hM : w413586) (d n : ℕ) :
    w351061.w725609 d (1 / (n + 1)) (w704379 G (fun b m => 2 * w509768 size w668957 b m) d n) :=
  hS d G _ hG h₅ hD w512847 hH hA (hF w927159 w668957 hV d G hk) hP hX hM n

end w439130.w966260.v534810
