module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

def w579128 (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure w692662 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  w370372 : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  w910063 : 0 < η
  w536597 : η ≤ 1 / 10000
  w917391 : 2 ≤ n

def w555039 (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def w121314 (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * w555039 N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def w927073 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (w121314 C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def w094317 (C A : ℝ) (r N₀ κ : ℕ) (w938284 T o ε : ℝ) : ℝ :=
  C * (C * ε + w579128 T) + C * r ^ 2 * w555039 N₀ κ T o + w938284 ^ (-A)

def w459056 (C A : ℝ) (r N₀ κ : ℕ) (w938284 T o ε : ℝ) : ℝ := C * (w094317 C A r N₀ κ w938284 T o ε + w579128 T)

def w750049 (C A : ℝ) (r N₀ κ : ℕ) (w938284 T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + w579128 T) + C * r ^ 2 * w555039 N₀ κ T o + w938284 ^ (-A) + w579128 T)

def w507534 (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * w555039 N₀ κ T o + w579128 T + C / T + w579128 T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def w250094 (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)


def w905775 (C : ℝ) : ℕ := ⌈Real.logb 2 C⌉₊ + 3

def v325187 (C cp : ℝ) : ℝ := 100 * C ^ 4 * (1 + 1 / cp) + w905775 C + 10

def v799560 (a : ℝ) : ℝ := max a 4 + 2

def w219224 (C A₁ : ℝ) : ℕ := ⌈C⌉₊ + 2 * ⌈A₁⌉₊ + 30

def w999873 (a x : ℝ) : ℝ := x ^ v799560 a

def w897044 (C A₁ a x : ℝ) : ℝ := w999873 a x ^ w219224 C A₁

def w545642 (C A₁ a x : ℝ) : ℝ := w897044 C A₁ a x ^ w219224 C A₁

def w747401 (C A₁ a x : ℝ) : ℝ := w545642 C A₁ a x ^ (30 * w219224 C A₁)

def w927159 (A₁ x : ℝ) : ℕ := ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊

def v989661 (a x : ℝ) : ℕ := ⌈w999873 a x ^ 25⌉₊

def v551004 (C A₁ a x : ℝ) : ℕ := ⌈w545642 C A₁ a x ^ (25 * C)⌉₊

def w570428 (C A₁ a x : ℝ) : ℕ := ⌈(10 * (w545642 C A₁ a x ^ C * v551004 C A₁ a x) + w747401 C A₁ a x ^ C) ^ 2⌉₊

def w656684 (C A₁ a : ℝ) : ℝ := 200 * C * v799560 a * (w219224 C A₁ : ℝ) ^ 3 + 2 * A₁ + 20

structure w535905 (C cp ϑ A₁ a x η : ℝ) (n m L side : ℕ) : Prop where
  w524779 : 1 ≤ C
  w426881 : 0 < cp
  w879527 : 0 < ϑ
  w042738 : 20 ≤ A₁
  w050245 : 1 ≤ x
  w835297 : x ^ (-a) ≤ η
  w551512 : η ≤ x ^ (-(4 : ℝ))
  w917391 : x ^ ϑ ≤ n
  w804391 : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  m_ge : cp * n ≤ m
  w206267 : m ≤ n
  w006229 : 1 ≤ L
  w455080 : (L : ℝ) ≤ x ^ a
  w512054 : n * Real.log x ^ 3 ≤ side
  w050013 : (side : ℝ) ≤ 2 * n * Real.log x ^ 3

structure w071001 (w364621 : ℕ) (B x a : ℝ) (n : ℕ) (T h Y E ρ o ε U δ : ℝ) : Prop where
  w487912 : x ^ w364621 ≤ T
  w712866 : T ^ w364621 ≤ h
  w275477 : w364621 * Real.log (h * T) ≤ B * Real.log x
  w771002 : Real.log Y ≤ B * Real.log x
  w005310 : 1 ≤ Y
  w261260 : 0 ≤ E
  w435526 : E ≤ (n : ℝ) ^ 3
  w462804 : ρ ≤ x ^ a
  w690389 : 0 ≤ o
  w301840 : o ≤ T ^ (-(7 / 10 : ℝ))
  w130531 : 0 ≤ ε
  w421817 : ε ≤ (n : ℝ) ^ (-(2 : ℝ))
  w832733 : 0 ≤ δ
  w883062 : T ^ (1 / 1000 : ℝ) / 4 ≤ U
  w185369 : U ≤ T ^ (1 / 1000 : ℝ) / 2

structure w755983 (C cp A₁ a x η : ℝ) (n m side : ℕ) (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ)
    (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ) : Prop where
  w123981 : w201609 = v325187 C cp
  w656361 : A = A₁ + 4
  r_eq : r = ⌊cp * m / 2⌋₊
  k₀_eq : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋
  w026254 : N₀ = v989661 a x
  w219194 : κ = w927159 A₁ x
  w771461 : N' = v551004 C A₁ a x
  w522047 : N'' = w570428 C A₁ a x
  eq_eq : eq' = side - 4 * n
  w138376 : e₁ = eq' - w905775 C * n
  w780560 : eq₂ = eq' - n
  w337322 : e₁' = e₁ - n
  w234979 : e₃ = e₁' - n
  w234438 : w700772 = w999873 a x
  w014974 : w938284 = w897044 C A₁ a x
  w442499 : w172159 = w545642 C A₁ a x
  w191272 : w750103 = w747401 C A₁ a x

end w920300.v599355.w148757.w361931
