module
public import P.M71087
public import P.M42899
public import P.M03900

@[expose] public section

namespace w387988.w345138

open w351061 Real Filter Topology Polynomial

def w439476 : Prop :=
  ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * w808530 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ H ^ A * (w856042 (b * w808530 f a b).natAbs : ℝ)

open Classical in
noncomputable def w945268 (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card

def w659879 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    |(w945268 f X : ℝ) - w466056 f 2 * X| ≤ C * (X : ℝ) ^ (1 - η)

def w939823 (f : ℤ[X]) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)

def w371935 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → w939823 f →
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def w810768 : Prop := w439476 → w043987

def w071692 : Prop := w439476 → w659879

def w432184 : Prop := w439476 → w371935

def w436707 (f : ℤ[X]) (X : ℝ) (m : ℤ) : Prop :=
  ∃ d : ℕ, Squarefree d ∧ X ^ (1 / 2 : ℝ) < d ∧ (d : ℤ) ^ 2 ∣ f.eval m

def w083967 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ (l : ℕ) (X₀ : ℝ),
    ∀ X : ℝ, X₀ ≤ X → ∀ m₁ m₂ m₃ : ℤ, X ≤ m₁ → m₁ + l < m₂ → m₂ + l < m₃ → (m₃ : ℝ) ≤ 2 * X →
      ((m₃ - m₁ : ℤ) : ℝ) ≤ X ^ η →
        ¬ (w436707 f X m₁ ∧ w436707 f X m₂ ∧ w436707 f X m₃)

def w836324 : Prop := w439476 → w083967

open Classical in
noncomputable def w534884 (f : ℤ[X]) (X : ℝ) : ℕ :=
  ((Finset.Icc ⌈X⌉ ⌊2 * X⌋).filter fun m : ℤ => w436707 f X m).card

def w720734 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    (w534884 f X : ℝ) ≤ C * X ^ (1 - η)

def w668230 : Prop := w083967 → w720734

open Classical in
noncomputable def w384475 (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => w436707 f X m).card

def w828730 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (w384475 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

def w050787 : Prop := w720734 → w828730

def w828661 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ d : ℕ, Squarefree d →
    (w829017 f (d ^ 2) : ℝ) ≤ C * (d : ℝ) ^ ε

open Classical in
def w777388 : Prop :=
  ∀ (f : ℤ[X]) (q X : ℕ), 1 ≤ q →
    |(((Finset.Icc 1 X).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card : ℝ) -
        (w829017 f q : ℝ) * X / q| ≤ w829017 f q

def w678229 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w829017 f (d ^ 2) / (d : ℝ) ^ 2 -
        w466056 f 2| ≤ C * (Y : ℝ) ^ (-(1 / 2 : ℝ))

def w878810 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε

def w351869 : Prop :=
  w828661 → w777388 → w828730 → w678229 → w878810 →
    w659879

open Classical in
def w663363 : Prop :=
  ∀ l : ℕ, l.Prime → ∀ a : ℤ, IsCoprime a l → ∀ X : ℕ, 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD (l : ℤ) ^ 2]),
        Real.log p ≤ ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (Real.log ((l : ℝ) ^ 2) + 5) + Real.log X

open Classical in
def w131435 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z X : ℕ, 2 ≤ z → 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p : ℕ => p.Prime ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ l ^ 2 ≤ X ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)),
      Real.log p ≤ C * ((X : ℝ) * Real.log z / z + Real.sqrt X * Real.log X + 1)

def w697759 : Prop := w663363 → w131435

open Classical in
noncomputable def w558004 (S : ℕ → Prop) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ S p then Real.log p / (p : ℝ) ^ s else 0

def w660985 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z : ℕ, 2 ≤ z → ∃ C' : ℝ,
    ∀ s : ℝ, 1 < s → s ≤ 2 →
      w558004 (fun p => ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)) s ≤
        C * (Real.log z / z) / (s - 1) + C'

def w817389 : Prop := w131435 → w828730 → w660985

open Classical in
def w229314 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → w939823 f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, c₀ * (Nat.totient (w145406 2 z) : ℝ) ≤
      (((Finset.range (w145406 2 z)).filter fun a : ℕ => a.Coprime (w145406 2 z) ∧
        ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (a : ℤ))).card : ℝ)

def w793585 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → w939823 f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      c₀ / (s - 1) - C ≤
        w558004 (fun p => ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (p : ℤ))) s

def w990060 : Prop := w229314 → w793585

def w440051 : Prop :=
  w660985 → w793585 → w371935

theorem w280544 (hC : w836324)
    (hD : w668230) (hL : w050787) (hR : w828661)
    (hK : w777388) (hP : w678229) (hT : w878810)
    (hA : w351869) : w071692 :=
  fun hM => hA hR hK (hL (hD (hC hM))) hP hT

theorem w429134 (hC : w836324)
    (hD : w668230) (hL : w050787) (w436837 : w663363)
    (w160648 : w697759) (hB : w817389) (hS : w229314)
    (w057948 : w990060) (hF : w440051) :
    w432184 :=
  fun hM => hF (hB (w160648 w436837) (hL (hD (hC hM)))) (w057948 hS)

end w387988.w345138
