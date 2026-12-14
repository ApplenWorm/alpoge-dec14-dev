module
public import P.M73460

@[expose] public section

namespace w439130.w966260.w451509

def w247342 (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def w315411 (b : ℕ) : ℕ := w247342 3 b
def w419404 (b : ℕ) : ℕ := w247342 8 b
def w547656 (b : ℕ) : ℕ := w247342 60 b
def w061699 (b : ℕ) : ℕ := w247342 4 b

def w431808 (w927159 : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (w927159 (w683768 i) + w547656 i + w061699 i + w141935 i + 100 * (i + 1) ^ 5)

def w021244 (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  w181706 (w431808 w927159) (fun b m => 2 * w439130.w966260.v534810.w509768 w683768 w668957 b m) d n

end w439130.w966260.w451509
