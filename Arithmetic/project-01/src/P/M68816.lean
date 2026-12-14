import P.M38132
import P.M00167
import P.M96112

namespace w595962

open w439130.w611278 w277889

def w188319 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1

def w867733 (g : ℕ) : ℕ :=
  w493923 g + 2 * (2 * w188319 g).factorial * ((w188319 g).factorial * (w188319 g * 2 ^ w188319 g))

def w054315 (g e : ℕ) : ℕ := w867733 g + 512 * 4 ^ g * e * w188319 g * g ^ 2 * (g + 1).factorial

def w683768 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + M ^ (2 * g * w188319 g) +
  4 * ((w188319 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (w188319 g).factorial) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  M ^ (8 * w188319 g) * ((w188319 g).factorial * (12 ^ (4 * (g + 1).factorial * g)) ^ w188319 g) ^ 4

def w860485 (g M e : ℕ) : ℕ := w023460 (w421983 (w683768 g M) (4 * w277345 g) 0 (4 ^ g * e))

def w495217 (g N : ℕ) : ℕ := 2 * N ^ 2 * 4 ^ N ^ (2 * g)

def w356859 (g M : ℕ) : ℕ :=
  w495217 g (M * ((g + 1) * ((g + 1) * M ^ 2) ^ g)) * (((g + 1) * M ^ 2) ^ g) ^ M ^ (2 * g)

end w595962
