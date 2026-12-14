import P.M16846

namespace w595962

open w277889

def w543411 (g : ℕ) : ℕ := 4 * w493923 g

def w179957 (g M : ℕ) : ℕ := w421983 (w563413 g M) 8 (4 * (g + 1)) (4 ^ g)

def w009558 (g M : ℕ) : ℕ := w410792 (w179957 g M) ^ (4 * M ^ 2) *
  (M ^ (8 * (g + 1))) ^ (w742928 (w179957 g M) * (4 * M ^ 2) * 4 ^ g)

def w965672 (g M : ℕ) : ℕ := (w009558 g M).factorial

end w595962
