module
public import P.M71087
public import P.M44073
public import P.M15260

@[expose] public section

namespace w387988

open w351061 Real Filter Topology WeierstrassCurve

def w923474 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def w160820 (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

noncomputable def w444119 (A B : ℤ) : ℝ :=
  Real.log (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2)

abbrev w131508 (A B : ℤ) : Type := (w923474 A B).toAffine.Point

noncomputable def w633609 {A B : ℤ} (P : w131508 A B) : ℝ :=
  limUnder atTop (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)

def w896388 {A B : ℤ} : w131508 A B → Prop
  | .zero => False
  | .some x _ _ => ∃ n : ℤ, x = n

def w905640 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    ∀ P : w131508 A B, ¬ IsOfFinAddOrder P → c * w444119 A B ≤ w633609 P

def w125553 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    ∀ P : w131508 A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(w160820 A B : ℝ)| ≤ w633609 P

def w532302 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B, IsOfFinAddOrder P →
    addOrderOf P ≤ N

def w438369 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ s : Finset (w131508 A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def w486246 : Prop :=
  ∃ C : ℕ, ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    ∀ G : AddSubgroup (w131508 A B), G.FG → ∀ s : Finset (w131508 A B),
      (∀ P ∈ s, P ∈ G ∧ w896388 P) → s.card ≤ C ^ (1 + Module.finrank ℤ G)

def w004377 : Prop := w672218 → w905640

def w900269 : Prop := w672218 → w125553

def w636150 : Prop := w672218 → w532302

def w821231 : Prop := w672218 → w438369

def w559982 : Prop := w672218 → w446045 → w486246

def w003640 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (w633609 P))

def w101506 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ (P : w131508 A B) (n : ℤ),
    w633609 (n • P) = (n : ℝ) ^ 2 * w633609 P

def w200687 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P Q : w131508 A B,
    w633609 (P + Q) + w633609 (P - Q) = 2 * w633609 P + 2 * w633609 Q

def w311496 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B,
    |w633609 P - P.naiveHeight| ≤ C * w444119 A B

def w902613 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B, w633609 P = 0 ↔ IsOfFinAddOrder P

def w730848 : Prop :=
  w003640 ∧ w101506 ∧ w200687 ∧ w902613

def w026787 {R : Type} [CommRing R] (A B : ℤ) (v : Fin 2 → R) : Fin 2 → R :=
  ![v 0 ^ 4 - 2 * A * v 0 ^ 2 * v 1 ^ 2 - 8 * B * v 0 * v 1 ^ 3 + A ^ 2 * v 1 ^ 4,
    4 * v 1 * (v 0 ^ 3 + A * v 0 * v 1 ^ 2 + B * v 1 ^ 3)]

def w657579 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • w026787 A B P.xRep

def w648901 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ a b : ℤ, IsCoprime a b →
    (Int.gcd (w026787 A B ![a, b] 0) (w026787 A B ![a, b] 1) : ℤ) ∣ 4 * w160820 A B

def w647439 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖w026787 A B v‖ - 4 * Real.log ‖v‖| ≤ C * w444119 A B

noncomputable def w643196 (A B : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | i + 1 => w026787 A B (w643196 A B i)

noncomputable def w014271 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, w643196 A B i 0 ^ (a i : ℕ) * w643196 A B i 1 ^ (3 - (a i : ℕ))

def w654151 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ j : ℕ,
    LinearIndependent ℚ (fun a : Fin j → Fin 4 => MvPolynomial.map (Int.castRingHom ℚ) (w014271 A B j a))

noncomputable def w103294 (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ :=
  Matrix.of fun a b => MvPolynomial.eval (v b) (w014271 A B j a)

def w941190 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    (∀ b, v b ≠ 0) → (∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1) →
      (w103294 A B j v).det ≠ 0

def w140124 : Prop := w654151 → w941190

def w524469 (p : ℕ) (q : ℚ) : Prop := 0 ≤ padicValRat p q

def w157552 (p : ℕ) (q : ℚ) : Prop := q = 0 ∨ 0 < padicValRat p q

def w116991 {A B : ℤ} (p : ℕ) : w131508 A B → Prop
  | .zero => False
  | .some x y _ => w524469 p x ∧ w157552 p y ∧ w157552 p (3 * x ^ 2 + A)

def w759418 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ w160820 A B →
    ∀ (j : ℕ), 1 ≤ j → ∀ v : (Fin j → Fin 4) → Fin 2 → ℤ,
      (p : ℤ) ^ (4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2) ∣ (w103294 A B j v).det

def w781043 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : w131508 A B,
    ¬ w116991 p P → ∀ a b : ℤ, IsCoprime a b → (∃ t : ℚ, ![(a : ℚ), b] = t • P.xRep) →
      ¬ (p : ℤ) ∣ (Int.gcd (w026787 A B ![a, b] 0) (w026787 A B ![a, b] 1) : ℤ)

def w430640 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → w131508 A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ w160820 A B ∧
          ∀ b (i : ℕ), ¬ w116991 p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, w633609 (P b) + C * 4 ^ j * j * w444119 A B

def w120704 : Prop :=
  w003640 → w657579 → w648901 → w647439 → w941190 →
    w759418 → w781043 → w430640

def w524345 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P Q : w131508 A B,
    ¬ w116991 p P → ¬ w116991 p Q → ¬ w116991 p (P - Q)

def w459879 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ w160820 A B →
    ¬ (p : ℤ) ∣ A → ∀ P : w131508 A B,
      ¬ w116991 p ((padicValInt p (w160820 A B) + 2).factorial • P)

def w050703 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ w160820 A B →
    (p : ℤ) ∣ A → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) → ∀ P : w131508 A B,
      ¬ w116991 p (12 • P)

def w284169 (A B : ℤ) : Finset ℕ :=
  (w160820 A B).natAbs.primeFactors.filter fun p => 5 ≤ p ∧ padicValInt p (w160820 A B) ≤ 56

def w745836 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    w444119 A B / 20 - C ≤ ∑ p ∈ w284169 A B, Real.log p

def w788293 : Prop := w672218 → w745836

def w735745 : Prop :=
  ∃ c J₀ : ℝ, 0 < c ∧ ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → J₀ ≤ w444119 A B →
    ∀ P : w131508 A B, ¬ IsOfFinAddOrder P → c * w444119 A B ≤ w633609 P

def w286319 : Prop :=
  w101506 → w430640 → w524345 → w459879 → w050703 →
    w745836 → w735745

def w083541 : Prop :=
  w311496 → w902613 → w735745 → w905640

def w350517 : Prop := w905640 → w125553

def w081800 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    ∀ P : w131508 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def w763623 : Prop :=
  w902613 → w430640 → w524345 → w459879 → w050703 →
    w745836 → w311496 → w081800

def w011803 : Prop :=
  ∀ A B u : ℤ, u ≠ 0 → w160820 A B ≠ 0 →
    Nonempty (w131508 A B ≃+ w131508 (u ^ 4 * A) (u ^ 6 * B))

def w691602 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∃ A' B' u : ℤ, u ≠ 0 ∧ w102580 A' B' ∧
    A = u ^ 4 * A' ∧ B = u ^ 6 * B'

def w671159 : Prop :=
  w011803 → w691602 → w081800 → w532302

def w106049 : Prop :=
  w657579 → w532302 → w438369

def w423764 : Prop :=
  w446045 → w905640 → w311496 → w200687 → w101506 →
    w438369 → w486246

theorem w906945 (hH : w730848) (hF : w657579) (hC : w648901)
    (hA : w647439) (hI : w654151) (w750152 : w140124)
    (w453659 : w759418) (hN : w781043) (w229152 : w120704) : w430640 :=
  w229152 hH.1 hF hC hA (w750152 hI) w453659 hN

theorem w883834 (hH : w730848) (w691566 : w311496) (w361707 : w430640)
    (w262360 : w524345) (w831488 : w459879) (hL2 : w050703)
    (hS : w788293) (hE : w286319) (w745764 : w083541) :
    w004377 :=
  fun w126156 => w745764 w691566 hH.2.2.2 (hE hH.2.1 w361707 w262360 w831488 hL2 (hS w126156))

theorem w431636 (hL : w004377) (hD : w350517) :
    w900269 :=
  fun w126156 => hD (hL w126156)

theorem w983599 (hH : w730848) (w691566 : w311496)
    (w361707 : w430640) (w262360 : w524345) (w831488 : w459879)
    (hL2 : w050703) (hS : w788293) (hT : w763623)
    (w335322 : w011803) (w388331 : w691602) (w590955 : w671159) :
    w636150 :=
  fun w126156 => w590955 w335322 w388331 (hT hH.2.2.2 w361707 w262360 w831488 hL2 (hS w126156) w691566)

theorem w556139 (hO : w636150) (hF : w657579)
    (hC : w106049) : w821231 :=
  fun w126156 => hC hF (hO w126156)

theorem w011953 (hH : w730848) (w691566 : w311496)
    (hL : w004377) (hT : w821231) (hI : w423764) :
    w559982 :=
  fun w126156 hHL => hI hHL (hL w126156) w691566 hH.2.2.1 hH.2.1 (hT w126156)

end w387988
