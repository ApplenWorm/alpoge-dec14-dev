module
public import P.M84161

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

structure w169977 where
  q₀ : Nat.Primes
  b : ℕ
  b₀ : ℕ
  b₁ : ℕ
  n : ℕ
  N : ℕ
  w773154 : 1 ≤ b
  w137423 : 2 * b * n ≤ b₁
  w903563 : b₁ + 2 * b * n + b ≤ b₀
  w142979 : 2 * b * n + n + 4 * b ≤ b₀
  X : (k : ℕ) → w131897 → ZMod ((q₀ : ℕ) ^ (b + 2 * b * (n - k - 1) + b₀))
  Z : w131897 → ZMod ((q₀ : ℕ) ^ b₀)
  R : w131897 → ZMod ((q₀ : ℕ) ^ b₁)
  w007812 : ℕ → w131897 → ZMod ((q₀ : ℕ) ^ b₁)
  w065886 : ℕ → w131897 → ZMod ((q₀ : ℕ) ^ b₀)
  w405995 : w369767 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (w007812 j ω, w065886 j ω))

namespace w169977
variable (L : w169977)

abbrev u : ℕ := (L.q₀ : ℕ) ^ L.b
abbrev s : ℕ := (L.q₀ : ℕ) ^ (2 * L.b)
abbrev B₀ : ℕ := (L.q₀ : ℕ) ^ L.b₀
abbrev M (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * (L.n - k) + L.b₀)
abbrev w990750 (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)

def w705506 : ℕ → w131897 → ℤ
  | 0 => w136914 L.Z
  | j + 1 => fun ω => (((w136914 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * w705506 j ω : ℤ) :
      ZMod (L.M (L.n - (j + 1)))).val : ℤ)

def w641148 (k : ℕ) : w131897 → ℤ := L.w705506 (L.n - k)

def w698976 (top : w131897 → ℤ) : ℕ → w131897 → ℤ
  | 0 => top
  | j + 1 => fun ω => (((w136914 (L.X (L.n - (j + 1))) ω + (L.q₀ : ℤ) * w698976 top j ω : ℤ) :
      ZMod (L.w990750 (L.n - (j + 1)))).val : ℤ)

def small (top : w131897 → ℤ) (k : ℕ) : w131897 → ℤ := L.w698976 top (L.n - k)

def w299127 (k j : ℕ) : w131897 → ℤ := if j < k then w136914 (L.X j) else L.w641148 j

def w603930 (c : ℤ) : w131897 → ℤ := fun ω => c * w136914 L.R ω

def w143513 (c : ℤ) (k j : ℕ) : w131897 → ℤ :=
  if j < k then w136914 (L.X j) else if j = L.n then w136914 L.R else L.small (L.w603930 c) j

end w169977
end w883580
