module
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial
open scoped Polynomial

abbrev w260135 : Type := MvPolynomial (Fin 2) ℚ

def ev (f : w260135) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def val (f : w260135) (z : ℤ × ℤ) : ℚ := ev f ((z.1 : ℚ), (z.2 : ℚ))

def w374878 : Prop := ∀ f : w260135, Set.range (val f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def w856689 (f : w260135) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def w678157 : Prop := ∀ f : w260135, BddBelow (Set.range (val f)) → w856689 f

def w237231 : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def w508086 : Prop := ∀ f : w260135, ¬ Set.BijOn (val f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

def v115716 (z : ℤ × ℤ) : ℝ := 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)|

def w141201 : Prop := ∀ (g₁ g₂ : w260135) (ε : ℝ), 0 < ε → ∃ (H : w260135) (C : ℝ), H ≠ 0 ∧ ∀ z, val H z ≠ 0 →
  |(val (pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂) z : ℝ)| ≤ C * v115716 z ^ ε * |(val (g₁ * g₂) z : ℝ)|

def w227225 : Prop := ∀ (H : w260135) (ε : ℝ), H ≠ 0 → 0 < ε → ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (ℤ × ℤ),
  (∀ z ∈ T, v115716 z ≤ Y ∧ val H z = 0 ∧ ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
    p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧ aeval ![p, q] H = 0) → (T.card : ℝ) ≤ C * Y ^ ε

def w731249 (f : w260135) (S : Set (ℚ × ℚ)) : Prop := ∃ (H : w260135) (δ C : ℝ), H ≠ 0 ∧ 0 < δ ∧ ∀ N : ℝ, 1 ≤ N →
  ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N ^ (1 - δ)

def w098372 (f : w260135) (S : Set (ℚ × ℚ)) : Prop := ∃ (M : ℤ) (b : ℚ), 0 < M ∧ ∀ z : ℤ × ℤ,
  ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → M ∣ z.1 → M ∣ z.2 → b ≤ val f z

def w284285 (σ : w260135 ≃ₐ[ℚ] w260135) (z : ℚ × ℚ) : ℚ × ℚ := (ev (σ (X 0)) z, ev (σ (X 1)) z)

def w850933 (f : w260135) (S : Set (ℚ × ℚ)) : Prop := ∃ (σ : w260135 ≃ₐ[ℚ] w260135) (c₀ : ℚ), w284285 σ 0 = 0 ∧
  (σ f).degreeOf 0 ≤ 1 ∧ ∀ c, c₀ < c → ∃ t₀ : ℚ, ∀ t, t₀ < t → w284285 σ (t, c) ∈ S

def v820467 (f : w260135) : Prop := (∃ (P : ℚ[X]) (Q : w260135), 2 ≤ P.natDegree ∧ f = Polynomial.aeval Q P) ∨
  ∃ (u v : w260135) (Δ : ℤ) (c e : ℚ), ¬ IsSquare Δ ∧ f = C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e

def w089941 (f : w260135) : Prop := ∃ (σ : w260135 ≃ₐ[ℚ] w260135) (c b : ℚ) (g : ℚ[X]), w284285 σ 0 = 0 ∧
  σ f = C c * X 1 ^ 2 + C b * X 1 + Polynomial.aeval (X 0) g

def w733592 (f : w260135) (S : Set (ℚ × ℚ)) : Prop := w850933 f S ∨ v820467 f ∨ (w089941 f ∧ ¬ w098372 f S)

def w960669 (lam : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def w447486 (lam : ℚ) (a κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def w518530 (R : ℝ → ℝ → Set (ℚ × ℚ)) (P : Set (ℚ × ℚ) → Prop) : Prop := ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ P (R κ c)

def w386538 (S : Set (ℚ × ℚ)) : Prop := ∀ A : ℚ, ∃ c : ℚ, ∀ z : ℚ × ℚ, |z.1| ≤ A * z.2 → c < z.2 → z ∈ S

def wt (lam : ℚ) (m : Fin 2 →₀ ℕ) : ℚ := m 0 * lam + m 1

def v256876 (f : w260135) (lam μ : ℚ) : Prop := (∀ m ∈ f.support, wt lam m ≤ μ) ∧ ∃ m ∈ f.support, wt lam m = μ

def v859438 (f : w260135) (lam μ : ℚ) : ℚ[X] :=
  ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 0) (f.coeff m)

def v490912 (f : w260135) (lam μ : ℚ) (a : ℝ) : ℕ := ((v859438 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a

def w566830 (f : w260135) (lam μ : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) := {z | ∃ a : ℝ, 0 < a ∧ 0 < v490912 f lam μ a ∧ z ∈ w447486 lam a κ c}

def v899157 (f : w260135) (S : Set (ℚ × ℚ)) : Prop := ∃ c : ℚ, 0 < c ∧ ∀ z ∈ S, ∀ m ∈ f.support,
  c * (|z.1| ^ m 0 * |z.2| ^ m 1) ≤ |ev f z|

def w483981 : Set (ℚ × ℚ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

def v887503 : Prop := ∀ (f : w260135) (ε : ℝ), 0 < ε → ∃ (H : w260135) (C : ℝ), H ≠ 0 ∧ 1 ≤ C ∧ ∀ z, val H z ≠ 0 → ∀ i j : ℕ,
  |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
    (C * v115716 z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|

def w304553 : Prop := w141201 → v887503

def w415724 : Prop := ∀ f : w260135, (∀ S S', S ⊆ S' → w731249 f S' → w731249 f S) ∧
  (∀ S S', w731249 f S → w731249 f S' → w731249 f (S ∪ S')) ∧
  ∀ A : ℚ, w731249 f {z | |z.1| ≤ A} ∧ w731249 f {z | |z.2| ≤ A}

def v858801 : Prop := ∀ (f H : w260135) (S : Set (ℚ × ℚ)) (δ C A : ℝ), H ≠ 0 → 0 < δ → (∀ z ∈ S, 1 ≤ z.2) →
  (∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 → (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A) →
  (∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧
    |(val f z : ℝ)| ≤ N ∧ B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ C * N ^ (1 - δ)) → w731249 f S

def w355330 : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
  (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + (N / L) ^ (1 / k : ℝ))

def w501375 : Prop := ∀ (g : w260135) (lam ν : ℚ) (A η : ℝ), (∀ m ∈ g.support, wt lam m ≤ ν) → 0 < η →
  ∃ c : ℝ, 1 ≤ c ∧ ∀ u v : ℝ, |u| ≤ A * v ^ (lam : ℝ) → c < v →
    |aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (v859438 g lam ν)| ≤ η * v ^ (ν : ℝ)

def w096092 : Prop := ∀ (f : w260135) (lam μ : ℚ) (a : ℝ), v256876 f lam μ → 0 < lam → 0 < a →
  ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
    e * v ^ ((μ : ℝ) - v490912 f lam μ a * lam) ≤ |aeval ![u, v] ((pderiv 0)^[v490912 f lam μ a] f)| ∧
    e * v ^ ((μ : ℝ) - v490912 f lam μ a) ≤ |aeval ![u, v] ((pderiv 1)^[v490912 f lam μ a] f)|

def w247711 : Prop := w501375 → w096092

def w069650 : Prop := ∀ (f : w260135) (lam μ : ℚ) (κ A : ℝ), v256876 f lam μ → 0 < lam → 0 < κ → ∃ c : ℝ, 0 < c ∧
  v899157 f (w960669 lam A c \ (w960669 lam κ c ∪ w566830 f lam μ κ c))

def w073058 : Prop := w501375 → w069650

def w424125 : Prop := ∀ (f : w260135) (lam μ : ℚ), v256876 f lam μ → 0 < lam →
  (∃ A : ℚ, w518530 (w960669 lam) fun S => v899157 f (S ∩ {z | A < z.1})) ∨
  ∃ w952561 μ' : ℚ, 0 < w952561 ∧ w952561 < lam ∧ v256876 f w952561 μ' ∧
    (v859438 f w952561 μ').natDegree = (v859438 f lam μ).natTrailingDegree ∧
    (v859438 f w952561 μ').natTrailingDegree < (v859438 f lam μ).natTrailingDegree ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ κ' : ℝ, 0 < κ' → ∃ c : ℝ, 0 < c ∧
      v899157 f (w960669 lam κ c \ (w960669 w952561 κ' c ∪ w566830 f w952561 μ' κ' c))

def w876538 : Prop := w069650 → w424125

def w359544 : Prop := ∀ (f : w260135) (S : Set (ℚ × ℚ)), v899157 f S → (∀ z ∈ S, 0 < z.1 ∧ 0 < z.2) →
  3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (2 ≤ f.degreeOf 0 ∨ ∃ A : ℚ, ∀ z ∈ S, z.1 ≤ A * z.2) → w731249 f S

def v394406 : Prop := ∀ (f : w260135) (S : Set (ℚ × ℚ)), f.totalDegree ≤ 2 → w386538 S →
  w850933 f S ∨ v820467 f ∨ f.degreeOf 0 ≤ 1

def w554255 : Prop := ∀ (f : w260135) (lam μ : ℚ) (a κ c : ℝ), v256876 f lam μ → 0 < lam → 0 < a → 0 < κ → 0 < c →
  w098372 f (w447486 lam a κ c) → Even (v490912 f lam μ a)

def w432195 : Prop := w501375 → w554255

def v774914 : Prop := ∀ (θ : ℝ) (e : ℕ), Irrational θ → (minpoly ℚ θ).natDegree = e + 1 → ∃ C : ℝ, ∀ (s t w l : ℝ)
  (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l → (∀ z ∈ T, |(z.1 : ℝ) - θ * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
    (T.card : ℝ) ≤ C * (1 + l * (w + w ^ (1 / e : ℝ)))

def w597018 : Prop := ∀ (f : w260135) (lam μ : ℚ) (a : ℝ), v256876 f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ v490912 f lam μ a → lam + v490912 f lam μ a * (1 + lam) < μ → w518530 (w447486 lam a) (w731249 f)

def w045873 : Prop := v887503 → v858801 → w355330 → w096092 → w597018

def w558872 : Prop := ∀ (f : w260135) (lam μ : ℚ) (a : ℝ), v256876 f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ v490912 f lam μ a → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  lam + v490912 f lam μ a * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ v490912 f lam μ a = 2) ∨
    (lam = 1 ∧ μ = 2 * v490912 f lam μ a + 1 ∧ ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3)) ∨
    (lam = 1 ∧ μ = 2 * v490912 f lam μ a ∧ 2 ≤ v490912 f lam μ a ∧ (minpoly ℚ a).natDegree = 2) ∨
    (μ = 2 ∧ v490912 f lam μ a = 1 ∧ (v859438 f lam μ).natTrailingDegree = 0)

def w931429 : Prop := ∀ (f : w260135) (a : ℝ), v256876 f (2 / 3) 4 → 0 < a → v490912 f (2 / 3) 4 a = 2 →
  w518530 (w447486 (2 / 3) a) (w731249 f)

def w333541 : Prop := ∀ (f : w260135) (a : ℝ), v256876 f (2 / 3) 4 → 0 < a → v490912 f (2 / 3) 4 a = 2 →
  ∃ (c r : ℚ) (g : w260135), c ≠ 0 ∧ 0 < r ∧ (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) ∧
    pderiv 1 f = C c * (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g)

def w952875 : Prop := ∀ (g : w260135) (r : ℚ) (e : ℝ), 0 < r → 0 < e → (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) →
  ∃ c Y₀ : ℝ, 0 < c ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
    (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ c * Y ^ (1 / 6 : ℝ)) →
    (∀ i, e * Y ≤ (z i).1 ∧ e * (z i).1 ≤ Y ∧ e * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧ e * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
    ∃ i, Y ^ (9 / 4 : ℝ) < |(val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) (z i) : ℝ)|

def w776325 : Prop := v887503 → v858801 → w355330 → w096092 → w333541 → w952875 → w931429

def w375132 : Prop := ∀ (f : w260135) (k : ℕ) (a : ℝ), v256876 f 1 (2 * k + 1) → 0 < a → Irrational a →
  ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3) → 1 ≤ k → v490912 f 1 (2 * k + 1) a = k →
  w518530 (w447486 1 a) (w731249 f)

def w737036 : Prop := v887503 → v858801 → w096092 → v774914 → w375132

def w106374 (f : w260135) (k : ℕ) (a b : ℝ) : Prop := ∃ (F : MvPolynomial (Fin 2) ℝ) (a' b' : ℝ), a' ≠ a ∧
  map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F ∧
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1

def w790625 : Prop := ∀ (f : w260135) (k : ℕ) (a : ℝ), v256876 f 1 (2 * k) → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  v490912 f 1 (2 * k) a = k → v820467 f ∨ ∃ b, w106374 f k a b

def w609631 : Prop := ∀ (f : w260135) (k : ℕ) (a b ε : ℝ), 2 ≤ k → 0 < ε → w106374 f k a b → ∃ (H : w260135) (C : ℝ), H ≠ 0 ∧
  w518530 (w447486 1 a) fun S => ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
    (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) ∧
    |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ C * (1 + |(val f z : ℝ)|) ^ (1 + ε)

def w849698 : Prop := v887503 → w609631

def w180748 : Prop := ∀ (f : w260135) (k : ℕ) (a b : ℝ), Irrational a → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  w106374 f k a b → w518530 (w447486 1 a) (w731249 f)

def w615837 : Prop := ∀ (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e →
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) →
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
    G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧ e * B ≤ |t i| ∧
      e * |t i| ≤ B ∧ |eval ![s i, t i] ((pderiv 0)^[k - 2] F)| ≤ G) →
    |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B)

def w880270 : Prop := v887503 → v858801 → v774914 → w609631 → w615837 → w180748

def w595080 : Prop := ∀ (f : w260135) (lam : ℚ), v256876 f lam 2 → 0 < lam → (v859438 f lam 2).natTrailingDegree = 0 →
  w089941 f

def w082436 : Prop := ∀ (f : w260135) (lam μ : ℚ) (a : ℝ), v256876 f lam μ → 0 < lam → 0 < a →
  v256876 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) ∧
  v490912 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) (a ^ (-(1 / lam : ℝ))) = v490912 f lam μ a

def w286944 : Prop := ∀ (lam : ℚ) (a κ c : ℝ), 0 < lam → 0 < a → 0 < κ →
  w518530 (w447486 lam a) (· ⊆ Prod.swap ⁻¹' w447486 (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c)

def v652689 : Prop := ∀ (σ : w260135 ≃ₐ[ℚ] w260135) (f : w260135) (S : Set (ℚ × ℚ)), w284285 σ 0 = 0 →
  (∀ z, ev (σ f) z = ev f (w284285 σ z)) ∧ Function.Bijective (w284285 σ) ∧
  (∀ M : ℤ, 0 < M → ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
    w284285 σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ))) ∧
  (v820467 (σ f) → v820467 f) ∧ (w089941 (σ f) → w089941 f) ∧ (w733592 (σ f) (w284285 σ ⁻¹' S) → w733592 f S) ∧
  ((∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, w284285 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) →
    w731249 (σ f) S → w731249 f (w284285 σ '' S))

def v163242 : Prop := ∀ (f : w260135) (lam μ : ℚ) (a : ℝ), v256876 f lam μ → 0 < lam → 0 < a → 1 ≤ v490912 f lam μ a →
  ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r) → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  w518530 (w447486 lam a) (w731249 f) ∨ v820467 f ∨ (w089941 f ∧ v490912 f lam μ a = 1)

def w303275 : Prop := w415724 → v652689 → w082436 → w286944 → w558872 → w597018 → w931429 → w375132 →
  w790625 → w180748 → w595080 → v163242

def w574161 : Prop := ∀ (f : w260135) (n : ℕ) (μ a s : ℚ), v256876 f n μ → 1 ≤ n → s ≠ 0 → ∃ σ : w260135 ≃ₐ[ℚ] w260135,
  (∀ z, w284285 σ z = (s * z.1 + a * z.2 ^ n, z.2)) ∧ v256876 (σ f) n μ ∧
  (v859438 (σ f) n μ).natTrailingDegree = v490912 f n μ a ∧ (σ f).degreeOf 0 = f.degreeOf 0 ∧
  (n = 1 → (σ f).totalDegree = f.totalDegree)

def w383386 : Prop := ∀ (f : w260135) (q : ℕ) (μ : ℚ) (a : ℝ), v256876 f (1 / q) μ → 1 ≤ q → 0 < a →
  q * v490912 f (1 / q) μ a ≤ (v859438 f (1 / q) μ).natDegree

def w739112 (f : w260135) (lam : ℚ) : Prop := ∀ S : Set (ℚ × ℚ), w518530 (w960669 lam) (· ⊆ S) →
  ((3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ w386538 S) → w518530 (w960669 lam) (w731249 f) ∨ w733592 f S ∨
    (¬ (3 ≤ f.totalDegree ∧ lam ≤ 1) ∧ f.degreeOf 0 ≤ 1)

def w748615 : Prop := ∀ (f : w260135) (n : ℕ) (μ a : ℚ) (S : Set (ℚ × ℚ)), v256876 f n μ → 1 ≤ n → w518530 (w447486 n a) (· ⊆ S) →
  3 ≤ f.totalDegree → (n = 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ g : w260135, v256876 g n μ → (v859438 g n μ).natTrailingDegree = v490912 f n μ a → w739112 g n) →
  w518530 (w447486 n a) (w731249 f) ∨ w733592 f S

def w291210 : Prop := w415724 → v652689 → w574161 → w748615

def w814256 : Prop := ∀ (f : w260135) (lam μ : ℚ) (a : ℝ) (S : Set (ℚ × ℚ)), v256876 f lam μ → 0 < lam → 0 < a →
  1 ≤ v490912 f lam μ a → w518530 (w447486 lam a) (· ⊆ S) → 3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ (g : w260135) (n : ℕ) (ν : ℚ), v256876 g n ν → 1 ≤ n → (v859438 g n ν).natTrailingDegree = v490912 f lam μ a →
    ((n : ℚ) = lam ∨ v490912 f lam μ a < (v859438 f lam μ).natDegree) → w739112 g n) →
  w518530 (w447486 lam a) (w731249 f) ∨ w733592 f S

def w330523 : Prop := w415724 → v652689 → w554255 → v163242 → w748615 → w082436 → w286944 → w383386 →
  w814256

def v750023 : Prop := ∀ (f : w260135) (lam : ℚ), f ≠ 0 → 0 < lam → w739112 f lam

def w085750 : Prop := w415724 → w424125 → w359544 → v394406 → w814256 → v750023

def v690086 : Prop := ∀ f : w260135, 3 ≤ f.totalDegree → w731249 f w483981 ∨ w733592 f w483981

def w219740 : Prop := w415724 → w069650 → w359544 → v652689 → w814256 → v750023 → v690086

def w112121 : Prop := ∀ f : w260135, w731249 f Set.univ ∨ w733592 f Set.univ

def w835462 : Prop := w415724 → v652689 → v394406 → v690086 → w112121

def v384566 : Prop := ∀ (G : w260135) (p q : ℚ[X]), Irreducible G → (0 < p.natDegree ∨ 0 < q.natDegree) →
  aeval ![p, q] G = 0 → ∃ (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ)), ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
    ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def w040161 : Prop := ∀ f G : w260135, Irreducible G → ∃ (E : Finset ℚ) (C : ℝ) (A : ℕ), ∀ z : ℤ × ℤ, val G z = 0 →
  val f z ∉ E → v115716 z ≤ C * (1 + |(val f z : ℝ)|) ^ A

def w048710 : Prop := ∀ f H : w260135, H ≠ 0 → ∃ (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ),
  (∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) ∧ ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val H z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) → (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

def w050875 : Prop := w227225 → w355330 → v384566 → w040161 → w048710

def w869498 : Prop := ∀ (f : w260135) (S : Set (ℚ × ℚ)), w850933 f S →
  ¬ Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S}

def w448136 : Prop := ∀ (f : w260135) (S : Set (ℚ × ℚ)), w850933 f S → BddBelow (Set.range (val f)) → v820467 f

def w896656 : Prop := ∀ f : w260135, w089941 f → ¬ Function.Injective (val f)

def w517788 : Prop := v652689 → w869498 ∧ w448136 ∧ w896656

def w566262 {q : ℕ} (χ : DirichletCharacter ℤ q) (m : ℕ) : Prop :=
  0 < m ∧ ∀ l : ℕ, l.Prime → χ (l : ZMod q) = -1 → Even (m.factorization l)

def w827422 : Prop := ∀ Δ : ℤ, ¬ IsSquare Δ → ∃ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q ∧ χ ≠ 1 ∧
  ∀ x y : ℤ, x ^ 2 - Δ * y ^ 2 ≠ 0 → w566262 χ (x ^ 2 - Δ * y ^ 2).natAbs

def w882342 : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, w566262 χ m ∧ (m : ℝ) ≤ Y) → ∑ m ∈ T, (1 / m : ℝ) ≤ C * Real.sqrt (Real.log Y)

def w324770 : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, w566262 χ m ∧ (m : ℝ) ≤ Y) → (T.card : ℝ) ≤ C * Y / Real.sqrt (Real.log Y)

def w191495 : Prop := w882342 → w324770

def w665932 : Prop := ∀ f : w260135, v820467 f → w856689 f

def w458703 : Prop := w355330 → w827422 → w324770 → w665932

def w896614 : Prop := ∀ f : w260135, w856689 f → ∃ n : ℕ, (n : ℚ) ∉ Set.range (val f)

def w204843 : Prop := w448136 → w112121 → w048710 → w665932 → w678157

def w320799 : Prop := w678157 → w896614 → w374878

def v984753 : Prop := ∀ (f : w260135) (S : Set (ℚ × ℚ)), S = w483981 ∨ S = Set.univ → w731249 f S →
  (∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
      (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def w779797 : Prop := w048710 → v984753

def w576023 : Prop := ∀ L : Finset (ℚ[X] × ℚ[X]), ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
  (l.1.eval r, l.2.eval r) ≠ ((x : ℚ), (y : ℚ))

def w223471 : Prop := w112121 → v984753 → w576023 → w869498 → w896656 → w665932 → w896614 →
  w508086

def v436139 (f : w260135) : Prop := ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, val f ((x : ℤ), (y : ℤ)) = (e (x, y) : ℚ)

def w224704 : Prop := ∀ f : w260135, v436139 f → f.totalDegree ≤ 2

def w725853 : Prop := v690086 → v984753 → w576023 → w869498 → w665932 → w896614 → w224704

def w504654 : Prop := ∀ f : w260135, v436139 f → f.totalDegree ≤ 2 →
  ∃ d e g : ℚ, 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def w975579 : Prop := w869498 → w665932 → w896614 → w504654

def w297390 : Prop := ∀ (f : w260135) (d e g : ℚ), v436139 f → 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g →
  g = 0 ∧ ((d = 3 ∧ e = 1) ∨ (d = 1 ∧ e = 3))

def w102854 : Prop := w224704 → w504654 → w297390 → w237231

structure w836271 : Prop where
  w063380 : w304553
  w956456 : w415724
  w972646 : v858801
  w419272 : w355330
  w351737 : w501375
  w229679 : w247711
  w474006 : w073058
  w503792 : w876538
  w073891 : w359544
  w226569 : v394406
  w942306 : w432195
  w088000 : v774914
  w923725 : w045873
  w576438 : w558872
  w402671 : w333541
  w812503 : w952875
  w576548 : w776325
  w603045 : w737036
  w865985 : w790625
  w417308 : w849698
  w490235 : w615837
  w317822 : w880270
  w649585 : w595080
  w990157 : w082436
  w536905 : w286944
  transport : v652689
  w131146 : w303275
  w896313 : w574161
  w529921 : w383386
  w014413 : w291210
  w039692 : w330523
  w078709 : w085750
  w742863 : w219740
  w350380 : w835462
  parameter : v384566
  w836093 : w040161
  w377090 : w050875
  w919885 : w517788
  w967193 : w827422
  w239582 : w882342
  w007950 : w191495
  w848976 : w458703
  w266775 : w896614
  w041310 : w204843
  w385827 : w320799
  w502141 : w779797
  w971852 : w576023
  w945186 : w223471
  w835326 : w725853
  w143120 : w975579
  w389934 : w297390
  w458694 : w102854

theorem w836271.w067306 (h : w836271) (J : w141201) (K : w227225) :
    w374878 ∧ w678157 ∧ w237231 ∧ w508086 := by
  have c := h.w063380 J
  have d := h.w229679 h.w351737
  have a := h.w474006 h.w351737
  have t := h.w131146 h.w956456 h.transport h.w990157 h.w536905 h.w576438
    (h.w923725 c h.w972646 h.w419272 d) (h.w576548 c h.w972646 h.w419272 d h.w402671 h.w812503)
    (h.w603045 c h.w972646 d h.w088000) h.w865985
    (h.w317822 c h.w972646 h.w088000 (h.w417308 c) h.w490235) h.w649585
  have s := h.w039692 h.w956456 h.transport (h.w942306 h.w351737) t
    (h.w014413 h.w956456 h.transport h.w896313) h.w990157 h.w536905 h.w529921
  have m := h.w742863 h.w956456 a h.w073891 h.transport s
    (h.w078709 h.w956456 (h.w503792 a) h.w073891 h.w226569 s)
  have w := h.w350380 h.w956456 h.transport h.w226569 m
  have v := h.w377090 K h.w419272 h.parameter h.w836093
  obtain ⟨o₁, o₂, w165681⟩ := h.w919885 h.transport
  have l := h.w848976 h.w419272 h.w967193 (h.w007950 h.w239582)
  have b := h.w041310 o₂ w v l
  exact ⟨h.w385827 b h.w266775, b,
    h.w458694 (h.w835326 m (h.w502141 v) h.w971852 o₁ l h.w266775)
      (h.w143120 o₁ l h.w266775) h.w389934,
    h.w945186 w (h.w502141 v) h.w971852 o₁ w165681 l h.w266775⟩

end w439130.v648205.w626428
