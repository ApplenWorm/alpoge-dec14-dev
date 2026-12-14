module
public import P.M52190
public import P.M79081
public import P.M10694
public import P.M92776
public import P.M66152

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961

structure w752184 (c c' w879939 cH m : ℕ) where
  sc : w816080
  sc₁ : w816080
  g : w566519
  L : ℕ
  q₀ : Nat.Primes
  ℓ : ℝ
  b : ℕ
  w375572 : ℕ
  k : ℕ
  T' : ℝ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  w507635 : c' ≤ m
  w698387 : 2 ≤ ℓ
  w272391 : sc.Y ≤ 4 * sc.lo
  w038052 : w111917 c' sc g
  w003863 : Real.log sc.Y ≤ ℓ
  w740741 : ℓ ≤ m
  w358998 : ℓ ^ c ≤ m
  w551512 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  w449399 : (m : ℝ) ^ c' ≤ Real.exp (L * g.η)
  w562556 : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  w127995 : (m : ℝ) ^ c' ≤ sc.T
  w248289 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ k
  w388802 : k * Real.log q₀ ≤ m * ℓ ^ 2
  w467997 : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ (n + w375572 + b) ∧
    Real.exp (ℓ ^ c) ≤ (q₀ : ℝ) ^ (n + w375572 + b)
  w920849 : w111917 w879939 sc g
  w993878 : (q₀ : ℝ) ≤ sc.T
  w755441 : g.K ≤ 2 * L
  w614845 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  w233750 : (g.β * sc.T) ^ w879939 ≤ (q₀ : ℝ) ^ b
  w796229 : sc.Y * (g.β * sc.T) ^ w879939 ≤ (q₀ : ℝ) ^ w375572
  w354613 : 2 * m + w375572 + b ≤ k
  w987983 : k * Real.log q₀ ≤ sc.T
  w085183 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (w879939 * (2 * m + 1)) ≤ (q₀ : ℝ) ^ k
  w475851 : (m : ℝ) ^ (c' * w879939) ≤ g.β
  w425495 : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * (k * Real.log q₀) +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  w146888 : sc.T ≤ T'
  w813536 : T'⁻¹ ≤ sc.e
  w795916 : w386538 cH sc g T'
  w668008 : (g.β * T') ^ cH ≤ sc.G
  w129711 : sc.τ ≤ (T' ^ cH)⁻¹
  w350539 : g.β⁻¹ ≤ sc.τ
  w455031 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ k
  w347380 : sc.Y * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ w375572
  w319990 : (Real.exp (L * g.η) * (m : ℝ) ^ 2) ^ 2 ≤ sc.T
  w767006 : Real.log q₀ ≤ L * g.η + 3 / m
  w118387 : g.η ≤ (m : ℝ)⁻¹
  w899194 : ((w375572 + b : ℕ) : ℝ) * Real.log q₀ ≤ ℓ ^ (c + 2)
  w394508 : Real.log sc.T ≤ ℓ
  w406701 : 2 ≤ Real.exp (L * g.η)
  w529335 : 8 * c * m ≤ sc.T

end w883580
