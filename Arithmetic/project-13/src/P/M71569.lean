import P.M44652

section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

def w066321 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def w148855 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def w330191 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def w949398 (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (w330191 k k + w148855 k + w066321 k)
end w439130
