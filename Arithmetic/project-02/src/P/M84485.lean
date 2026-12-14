module
public import P.M19231
public import P.M01369

@[expose] public section

noncomputable section

namespace w439130.w250134
open NumberField Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

def w698571 (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) (x y : K)
    (n : ℕ) (w : K) : Prop :=
  ∃ P Q : F[X][Y], (w438057 F J).w284285.size P ≤ n ∧ (w438057 F J).w284285.size Q ≤ n ∧
    aevalAeval x y Q ≠ 0 ∧ w * aevalAeval x y Q = aevalAeval x y P

structure w194980.w854440 {g d c : ℕ} (X : w194980 g d) (J : ℝ) (e : Fin (w738265 g d) → X.K)
    (la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)) (k n : ℕ) (t : X.K) : Prop where
  mem : t ∈ X.w404988 k
  small : w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) n
    (t / w093574 X.F X.x (w125730 (w816767 e la)) ^ k)

variable {s : w119141} {d : ℕ} {Ω Ω' : Type}

structure w936449.w841495 (V : w936449 s d Ω) (n : ℕ) : Prop where
  poly : ∀ o, (w438057 (V.X o).F (V.J o)).v185148.size (V.C o).π ≤ n
  value : ∀ o a, (w438057 (V.X o).F (V.J o)).size ((V.C o).a a) ≤ n

structure w084521.w841495 {hT : w177396} (V : w084521 hT s d Ω) (n : ℕ) : Prop where
  w290048 : V.tow936449.w841495 n
  basis : ∀ o a, (V.X o).w854440 (V.J o) (V.e o) (V.w623496 s.σ.w827718) a.1.1 n (V.f o a)
  w630835 : V.w630835 ≤ n
  w946033 : V.w946033 ≤ n

variable {m n : ℕ}

theorem w698571.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ}
    {x y w : K} (h : w698571 F J x y m w) (hm : m ≤ n) : w698571 F J x y n w :=
  let ⟨P, Q, hP, hQ, h⟩ := h
  ⟨P, Q, hP.trans hm, hQ.trans hm, h⟩

theorem w194980.w854440.mono {g c k : ℕ} {X : w194980 g d} {J : ℝ} {e : Fin (w738265 g d) → X.K}
    {la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)} {t : X.K} (h : X.w854440 J e la k m t) (hm : m ≤ n) :
    X.w854440 J e la k n t :=
  ⟨h.mem, h.small.mono hm⟩

theorem w936449.w841495.mono {V : w936449 s d Ω} (h : V.w841495 m) (hm : m ≤ n) : V.w841495 n :=
  ⟨fun o => (h.poly o).trans hm, fun o a => (h.value o a).trans hm⟩

theorem w084521.w841495.mono {hT : w177396} {V : w084521 hT s d Ω} (h : V.w841495 m) (hm : m ≤ n) :
    V.w841495 n :=
  ⟨h.w290048.mono hm, fun o a => (h.basis o a).mono hm, h.w630835.trans hm, h.w946033.trans (Nat.cast_le.2 hm)⟩

def w346185 (Γ : ℕ → ℕ) : Prop :=
  ∀ g d m b : ℕ, 2 ≤ g → 0 < m → g ≤ b → d ≤ b → m ≤ b → ∀ X : w194980 g d, X.w848576 (w256659 g) →
    ∀ (J : ℝ) (e : Fin (w738265 g d) → X.K), X.v162710 J e → Γ b * X.size ≤ J → X.v377743 (J / m)

end w439130.w250134
