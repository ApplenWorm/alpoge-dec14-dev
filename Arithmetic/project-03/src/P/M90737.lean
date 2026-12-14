module
public import P.M91156
public import P.M62272

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

def w780044 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def w818331 (N t : ℕ) : ℕ := w780044 N t ^ 2
def w051587 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def w530183 (N q : ℕ) : ℕ := N + (w051587 N q + 1) * N + w051587 N q
def w786239 (N q : ℕ) : ℕ := w051587 N q + 2 * w530183 N q + 4
def w852908 (N q t : ℕ) : ℕ := 16 * N * w786239 N q * (t + 1)
def w907265 (N q t : ℕ) : ℕ := 4 ^ ((w852908 N q t + 3 + w051587 N q + 1) / 2) - 1
def w493496 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (w852908 N q t + w786239 N q) + 1
def w391680 (N q d t : ℕ) : ℕ := (4 * w907265 N q t + 1) * (w907265 N q t + 1) * (w818331 N t + 1) + 8 * w493496 N q d t + 5
def w851471 (N q d t : ℕ) : ℕ := d * ((w907265 N q t + 1) * N * (w852908 N q t + w786239 N q) + 1)
def w376178 (N q d t : ℕ) : ℕ := N * (w852908 N q t + w786239 N q) * w391680 N q d t
def w598375 (N q t : ℕ) (g : w111218 N q (w818331 N t)) : ℕ :=
  w852908 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - w786239 N q
def w710829 (N q t : ℕ) : ℕ := w852908 N q t * N * w818331 N t
def w457337 (N q d t : ℕ) : ℕ := w420466 (w907265 N q t) (w376178 N q d t)
def w540520 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * w391680 N q d t * (2 * w493496 N q d t * w851471 N q d t + 2 * w493496 N q d t) + w391680 N q d t +
    2 * w457337 N q d t * N)
def w494067 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * w457337 N q d t
  | j + 2 => w494067 N q d t u (j + 1) + w457337 N q d t +
      (d - 1) * (4 * (w494067 N q d t u (j + 1) + w457337 N q d t) + 2 + w540520 N q d t u)
def w970884 (N q d t u j : ℕ) : ℕ := 4 * (w494067 N q d t u (j - 1) + w457337 N q d t) + 2 + w540520 N q d t u
def w765310 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => w391680 N q d t
  | j + 1 => w970884 N q d t u (j + 2)
def w823957 (N q t : ℕ) : ℕ := q * (w818331 N t + 1) ^ N
def w951485 (N q d t : ℕ) : ℕ :=
  4 * w493496 N q d t * w851471 N q d t + 4 * w493496 N q d t + w710829 N q t * w823957 N q t * (8 * d * N + 8) + 4 * N + 4
def w898457 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + w907265 N q t + w818331 N t + w493496 N q d t + w391680 N q d t + w851471 N q d t + w710829 N q t +
    w376178 N q d t + w457337 N q d t + w540520 N q d t u + w494067 N q d t u (d + 1) + w970884 N q d t u (d + 1) +
    w951485 N q d t + w823957 N q t + 10) ^ 8

def w183004 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : w549288 N q d (w818331 N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * w493496 N q d t + 1 / (2 * w851471 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * w493496 N q d t + c ρ i + 1 / (2 * w851471 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * w493496 N q d t - (w852908 N q t * ∑ i, c ρ i + N * w786239 N q) + 1 / (2 * w851471 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * w493496 N q d t : ℝ), (2 * w493496 N q d t + 1 / (2 * w851471 N q d t)) * w851471 N q d t + 2 * w493496 N q d t,
      w951485 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, w951485 N q d t, w951485 N q d t] : Fin 8 → ℝ) k
  | _ => w951485 N q d t

def w311434 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * w493496 N q d t * w851471 N q d t + w493496 N q d t + 1) * w391680 N q d t
  | j + 1 => d * (w391680 N q d t * ((2 * w493496 N q d t + 1 / (2 * w851471 N q d t)) * w851471 N q d t + 2 * w493496 N q d t) +
      w457337 N q d t * N) + (1 + 1 / (4 * d)) * h' * w494067 N q d t u (j + 2)

end w439130.v447140.v804606
