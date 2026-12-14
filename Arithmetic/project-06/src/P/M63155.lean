import P.M40062
import P.M85779

namespace w439130.w906888
open w439130.D

def w998672 (a N : ℕ) : ℕ := (w579948 a N 0 + 1) * (64 * (a + N + 2) ^ 8)
def w712640 (a N : ℕ) : ℕ := 64 * (a + N + 2) ^ 8
def w916409 (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def w124985 (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def w639034 (a N : ℕ) : ℕ := w916409 a N + w124985 a N
def w826041 (a N : ℕ) : ℕ := (a + N + 2) ^ 16
def w768112 (B : ℕ → ℕ) (a N : ℕ) : ℕ := w305037 w998672 w712640 w639034 w826041 B a N

end w439130.w906888
