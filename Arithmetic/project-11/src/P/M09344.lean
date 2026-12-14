import P.M39043
import P.M79881

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606

def w982458 (N t : ℕ) : ℕ := 64 * N * (t + 1)
def w401937 (N q t : ℕ) : ℕ := w982458 N t ^ 2 * (2 * w051587 N q) - 1
def w362988 (N q t : ℕ) : ℕ := 48 * N * (w401937 N q t + 1) * (t + 1)
def w757562 (N q d t : ℕ) : ℕ := (4 * w401937 N q t + 4) * (w401937 N q t + 1) * (w362988 N q t + 1) + 8 * w493496 N
    q d t + 5
def w121947 (N q d t : ℕ) : ℕ := d * ((w401937 N q t + 1) * N * (w852908 N q t + w786239 N q) + 1)
def w658495 (N q d t : ℕ) : ℕ := N * (w852908 N q t + w786239 N q) * w757562 N q d t
def w988487 (N q t : ℕ) : ℕ := (w362988 N q t - w401937 N q t) * w852908 N q t
def w492922 (N q t : ℕ) : ℕ := w852908 N q t * N * w362988 N q t
def w844545 (N q d t : ℕ) : ℕ := w244155 (w401937 N q t) (w658495 N q d t)
def w609865 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * w757562 N q d t * (2 * w493496 N q d t * w121947 N q d t + 2 * w493496 N q d t) + w757562
      N q d t +
    2 * w844545 N q d t * N)
def w048044 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * w844545 N q d t
  | j + 2 => w048044 N q d t u (j + 1) + w844545 N q d t +
      (d - 1) * (4 * (w048044 N q d t u (j + 1) + w844545 N q d t) + 2 + w609865 N q d t u)
def w041529 (N q d t u j : ℕ) : ℕ := 4 * (w048044 N q d t u (j - 1) + w844545 N q d t) + 2 + w609865 N q d t u
def w055593 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => w757562 N q d t
  | j + 1 => w041529 N q d t u (j + 2)
def w016952 (N q _t : ℕ) : ℕ := q * N
def w458572 (N q t : ℕ) : ℕ := 8 * N * w362988 N q t * (t + 1)
def w993189 (N q d t : ℕ) : ℕ :=
  4 * w493496 N q d t * w121947 N q d t + 4 * w493496 N q d t + w492922 N q t * w016952 N q t * (8 * d * N + 8) +
      4 * N + 4
def w040448 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + w401937 N q t + w362988 N q t + w493496 N q d t + w757562 N q d t + w121947 N q d t + w492922 N q t +
    w658495 N q d t + w844545 N q d t + w609865 N q d t u + w048044 N q d t u (d + 1) + w041529 N q d t u (d + 1) +
    w993189 N q d t + w016952 N q t + 10) ^ 8

def w414595 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : w295913 N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * w493496 N q d t + 1 / (2 * w121947 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * w493496 N q d t + c ρ i + 1 / (2 * w121947 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * w493496 N q d t - (w852908 N q t * ∑ i, c ρ i + N * w786239 N q) + 1 / (2 * w121947 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * w493496 N q d t : ℝ), (2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496
        N q d t,
      w993189 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, w993189 N q d t, w993189 N q d t] :
              Fin 8 → ℝ) k
  | _ => w993189 N q d t

def w345651 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * w493496 N q d t * w121947 N q d t + w493496 N q d t + 1) * w757562 N q d t
  | j + 1 => d * (w757562 N q d t * ((2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N
      q d t) +
      w844545 N q d t * N) + (1 + 1 / (4 * d)) * h' * w048044 N q d t u (j + 2)

theorem w065864 {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) : w988487 N q t ≤ w492922 N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

end w403962.w560503.w338905
