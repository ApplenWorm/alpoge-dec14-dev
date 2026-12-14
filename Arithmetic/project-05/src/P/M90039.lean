module
public import P.M34241

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial

def w786390 (r H : ℕ) : ℕ := (2 * r).factorial * (r * H + 1) ^ (2 * r)

def w405118 (r H k : ℕ) : ℕ := (w786390 r H * H) ^ k

def w843416 (r M : ℕ) : ℕ := (r + 1) ^ ((r + 1) ^ M)

def w008147 (r H N : ℕ) : ℕ := w843416 2 (4 * r * N) * ((r + 1) * (H + 1))

def w839403 (r H k N Cb : ℕ) : ℕ :=
  r + w008147 r H N * (Cb + 5 * (w405118 r H 2 * w843416 r 100)) +
    5 * (w405118 r H k * w843416 r 100)

end w439130.w859866.w451509
