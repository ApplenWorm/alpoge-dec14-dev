module
public import P.M56484
public import P.M71087
public import P.M29992
public import P.M48689

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.v896959
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w357961.w560388.w574028 (ex)

abbrev v574918 (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace v574918
variable {r : ℕ}
abbrev v599770 : v574918 r := .inl 0
abbrev v641011 : v574918 r := .inl 1
abbrev v604374 : v574918 r := .inl 2
abbrev w277002 : v574918 r := .inl 3
abbrev a : v574918 r := .inl 4
abbrev b : v574918 r := .inl 5
abbrev c : v574918 r := .inl 6
abbrev m : v574918 r := .inl 7
abbrev s : v574918 r := .inl 8
abbrev t : v574918 r := .inl 9
abbrev v034202 : v574918 r := .inl 10
abbrev q (i : Fin 3) : v574918 r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : v574918 r := .inr (.inr (v, j))
end v574918

def w857491 (r : ℕ) (v : Fin 3) : MvPolynomial (v574918 r) ℤ := ∏ j, X (v574918.u v j) ^ ex r j
def w464261 (r : ℕ) : MvPolynomial (v574918 r) ℤ := ∏ v, ∏ j, X (v574918.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (v574918 r) ℤ :=
  ![X v574918.v604374 - w857491 r 0 * (w857491 r 2 * X (v574918.q 1) + X v574918.v641011 ^ r * w857491 r 1 * X (v574918.q 2)),
    X v574918.w277002 - w857491 r 1 * (w857491 r 2 * X (v574918.q 0) - X v574918.v599770 ^ r * w857491 r 0 * X (v574918.q 2)),
    X v574918.a - X v574918.v599770 ^ r * X v574918.v604374,
    X v574918.b - X v574918.v641011 ^ r * X v574918.w277002,
    X v574918.c - (X v574918.a + X v574918.b),
    X v574918.m - (X v574918.s * X v574918.b + X v574918.t * X v574918.a),
    X v574918.v034202 - w464261 r]
def w031609 (r : ℕ) : ℕ → v574918 r
  | 0 => v574918.v034202
  | _ + 1 => v574918.c

def w355979 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def w354531 (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def v387176 (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => w355979 m * (l - (2 * s + 1))
  | j + 1 => w354531 d κ (j + 1)
def w868153 (d r s l m κ : ℕ) (τ : v574918 r → ℝ) : ℕ → ℝ
  | 0 => d * w355979 m * ((τ v574918.v604374 + τ v574918.w277002) * (l + s) + (τ v574918.v599770 + τ v574918.v641011) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ v574918.a) (max (τ v574918.b) (τ v574918.c)) +
      ((d - 1) * τ v574918.c + τ v574918.m) * ∑ i ∈ Finset.range (j + 1), (w354531 d κ (i + 1) : ℝ)
def w500368 (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (w355979 m * (l + s + 1) + w354531 d κ (d + 1))

def w117238 (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      w199037 p _ K h ∈ w693388 p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def w749925 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : v574918 r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (v129527 K fun _ : v574918 r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => w317477 p (fun _ : v574918 r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, w199037 p _ K (X (w031609 r j, i))) ^ g j

def w292731 : Prop :=
  ∀ s l m κ d r k : ℕ, w117238 s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → w500368 d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : v574918 r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      w199037 p _ (w080701.w702044 p) (∏ i, X (v574918.c, i) ^ e i * X (v574918.m, i) ^ e' i) ∈
        w749925 p (w080701.w702044 p) d r m k τ (w868153 d r s l m κ τ) (v387176 d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def w168457 (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def w627752 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure w406886 (d r : ℕ) (δ h o : ℝ) (z : v574918 r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z v574918.c ≠ 0 ∧ z v574918.m ≠ 0
  all : ∀ x, w168457 (z x) ≤ 10 * d * h
  w641148 : ∀ x ∈ ({v574918.v604374, v574918.w277002, v574918.a, v574918.b, v574918.c} : Set (v574918 r)), w168457 (z x) ≤ h + o
  unit : w168457 (z v574918.v599770) ≤ h / r + o ∧ w168457 (z v574918.v641011) ≤ h / r + o
  small : w168457 (z v574918.m) ≤ o
  w597550 : d * (h - o) ≤ v023688 (Algebra.norm ℤ (z v574918.c))
  lo : d * (w168457 (z v574918.v604374) + w168457 (z v574918.w277002) + h * (δ - 6 / r) - o) ≤ v023688 (Algebra.norm ℤ (z v574918.v034202))
  hi : v023688 (Algebra.norm ℤ (z v574918.v034202)) ≤ 10 * d * h
end Field

def w797187 (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → w351061.w647290 x ≤ (1 - δ) * w351061.ht x →
      cF d r * w627752 F ≤ w351061.ht x →
      ∃ (h : ℝ) (z : v574918 r → 𝓞 F), w351061.ht x ≤ h ∧ w406886 d r (δ / 2 ^ (d + 2)) h (cF d r * w627752 F) z

def w807948 (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def w900349 (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def w466947 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := w807948 d t * cF d (w807948 d t) + J₀ + Q + 1

def w198344 : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), w797187 cF → w292731 → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → w117238 s (w900349 s d t) m κ →
    w763284 d (v574918 (w807948 d t)) (Fin 7) (m + 1) (d + 1) (w500368 d (w807948 d t) s (w900349 s d t) m κ) J₀ Q →
    w351061.w588642 d (1 / (t + 1)) (w466947 cF d t J₀ Q)

end w439130.v896959
