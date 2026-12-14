import P.M33178

section

noncomputable section
namespace w403962.w820376.w552837
open Polynomial

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def w573890 (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def w254519 (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def w364608 (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (w573890 n (w254519 n g)) (hasseDeriv k g)).charpoly

def v446644 : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ v446644 n (w254519 n g) ++
      (List.range (n + 1)).flatMap fun k => v446644 n (w364608 n k g)

def v622635 {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def w488361 {d : ℕ} (t : Fin d → R) : List R :=
  v446644 d (v622635 t) ++ v446644 d ((-1) ^ d * (v622635 t).comp (1 - X))
end Symbols

def w874400 : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ) (t : Fin d → R), w488361 (φ ∘ t) = (w488361 t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, w759676.v721114 2 (w006416 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def w569701 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ), G.natDegree ≤ n → G.eval 1 = 0 →
    (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) → w (G.coeff k) ≤
      4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
          (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def w285178 {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def w558153 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
  (a : Fin n → R) (h : R[X]), (aeval (w573890 n (∏ i, (X - C (a i)))) h).charpoly = ∏ i,
      (X - C (h.eval (a i)))

def w951292 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
  (g : (PowerSeries L)[X]), g.Monic → g.natDegree = n →
    (∀ s ∈ v446644 n g, PowerSeries.coeff 0 s = 0 → s = 0) → ∃ a : Fin n → PowerSeries L, g = ∏ i,
      (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧ ∀ i j,
          PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def w704203 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ v446644 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (w285178 s) ≤ 1) →
    w (w285178 x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ v446644 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (w285178 s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (w285178 x - ρ * e) < 1

def w202056 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ v446644 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (w285178 s) ≤ 1) → w (w285178 x) ≤ 1

def w693130 : Prop := w107927 → w558153 → w951292
def w764074 : Prop := w558153 → w951292 → w569701 → w704203 ∧
    w202056

end w403962.w820376.w552837
