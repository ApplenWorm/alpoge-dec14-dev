module
public import P.M89109

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

def w272657 (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def w136414 (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def w883187 (N q t : ℕ) : ℕ := w272657 N t ^ 2 * w136414 N q - 1
def w844682 (N q t : ℕ) : ℕ := w272657 N t ^ 2 * w136414 N q - w272657 N t * w136414 N q - 1
def w633402 (N q t : ℕ) : ℕ := 3 * w272657 N t * w136414 N q + 1
def v694618 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (w844682 N q t + w633402 N q t) + 1
def w040587 (N q d t : ℕ) : ℕ := 4 * w883187 N q t + 8 * v694618 N q d t + 5
def w239445 (N q d t : ℕ) : ℕ := d * (N * (w844682 N q t + w633402 N q t) ^ 2 + 1)
def w009288 (N q d t : ℕ) : ℕ := N * (w844682 N q t + w633402 N q t) * w040587 N q d t
def w582906 (N q t : ℕ) : ℕ := 16 * N * w883187 N q t * (t + 1)
def w721260 (N q t : ℕ) : ℕ := (w582906 N q t - w883187 N q t) * w844682 N q t
def w039577 (N q d t : ℕ) : ℕ := (2 * w009288 N q d t) ^ 4 ^ w883187 N q t + (w883187 N q t + 1) * w009288 N q d t
def w495167 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * w040587 N q d t * (2 * v694618 N q d t * w239445 N q d t + 2 * v694618 N q d t) + w040587 N q d t +
    2 * w039577 N q d t * N)
def w736415 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * w039577 N q d t
  | j + 2 => w736415 N q d t u (j + 1) + w039577 N q d t +
      (d - 1) * (4 * (w736415 N q d t u (j + 1) + w039577 N q d t) + 2 + w495167 N q d t u)
def w973662 (N q d t u j : ℕ) : ℕ := 4 * (w736415 N q d t u (j - 1) + w039577 N q d t) + 2 + w495167 N q d t u
def w727033 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => w040587 N q d t
  | j + 1 => w973662 N q d t u (j + 2)
def w866739 (N q d t : ℕ) : ℕ :=
  4 * v694618 N q d t * w239445 N q d t + w721260 N q t * q * N + 4 * v694618 N q d t + 4 * N + 4
def w093005 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + w883187 N q t + w582906 N q t + v694618 N q d t + w040587 N q d t + w239445 N q d t + w721260 N q t + w009288 N q d t +
    w039577 N q d t + w495167 N q d t u + w736415 N q d t u (d + 1) + w973662 N q d t u (d + 1) + w866739 N q d t + 10) ^ 8

def w226979 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : w295913 N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * v694618 N q d t + 1 / (2 * w239445 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * v694618 N q d t + c ρ i + 1 / (2 * w239445 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * v694618 N q d t - (w844682 N q t * ∑ i, c ρ i + N * w633402 N q t) + 1 / (2 * w239445 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * v694618 N q d t : ℝ), (2 * v694618 N q d t + 1 / (2 * w239445 N q d t)) * w239445 N q d t + 2 * v694618 N q d t, w866739 N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, w866739 N q d t, w866739 N q d t] : Fin 8 → ℝ) k
  | _ => w866739 N q d t

def w576837 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * v694618 N q d t * w239445 N q d t + v694618 N q d t + 1) * w040587 N q d t
  | j + 1 => d * (w040587 N q d t * ((2 * v694618 N q d t + 1 / (2 * w239445 N q d t)) * w239445 N q d t + 2 * v694618 N q d t) +
      w039577 N q d t * N) + (1 + 1 / (4 * d)) * h' * w736415 N q d t u (j + 2)

end w439130.v447140.v804606
