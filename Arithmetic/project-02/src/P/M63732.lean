import P.M97649
import P.M60174
import P.M44363
import P.M18430
import P.M49103
import P.M73564
import P.M24403
import P.M71588
import P.M44652
import P.M95459
import P.M10147
import P.M66270
import P.M91550
import P.M17239
import P.M12005
import P.M10989
import P.M22706

namespace w439130.v849713
open D E

def w300870 (r n M : ℕ) : ℕ := w949381.w714063 n (r * M)
def w939216 (r c f s : ℕ) : ℕ := r + c + s * f + s * r + 1
def v008772 (b n k : ℕ) : ℕ := 2 * k * w497490.w472919 b n (20 * k ^ 4)
def w400066 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def w486657 (b k : ℕ) : ℕ := (2 * k + 2) ^ (7 * b + 13)
def w316588 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)
def w183009 : ℕ → ℕ → ℕ → ℕ :=
  w316249 (w528330 (w998672 w316588) w322994)
    (w639034 (w713290 w316588) w450743) (w712640 w316588)
def w210927 (a N d : ℕ) : ℕ := w949398 (w040448 a N d)
def w019674 (a N d : ℕ) : ℕ := w486657 (24 * d + 28) (w735106.w093005 (w210927 a N d))
def w991464 (a N d : ℕ) : ℕ := v008772 (24 * d + 28) 2 (w019674 a N d)
def w338964 (a N d : ℕ) : ℕ := (w400066 (w991464 a N d) + 1) * w019674 a N d
def v739766 (a N d : ℕ) : ℕ := w183009 a N d * ((w338964 a N d + 1 + 1) * w210927 a N d + 1)
def shift (a N d : ℕ) : ℕ := max (max (w816080.w967671 2 (w991464 a N d)) (w338964 a N d))
  ((10 ^ 4 * w210927 a N d ^ 8 * (w338964 a N d + 1)) ^ 2)

end w439130.v849713

noncomputable section
namespace w439130.v849713
open E w357961 w357961.w560388.w846893

section Calculus
open MvPolynomial w949381

def w668204 : Prop := ∀ (r n M p : ℕ) [Fact p.Prime], w300870 r n M < p →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : v129527 K fun _ : Fin r => n),
    0 < θ → N ≤ M * θ → Q ∈ w271546 p _ K 1 N →
    (∀ ω : Fin r → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w300870 r n M) → Q ∈ w084218 _ K (w664217 p K ω) 1 θ) → Q = 0

def w978957 : Prop := w668204 → w846084.w158538 w300870

def w338262 : Prop := ∀ (T : w673368) (b : ℕ), T.v855993 → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b →
  w555833 T (w816080.w967671 T.n (v008772 b T.n T.k)) (w400066 (v008772 b T.n T.k))

structure w077896 (r b n s k R : ℕ) : Prop where
  w641148 : 100 * k ^ 3 + 24 ≤ R
  count : w769371 k s s / R < (w864701 k s / 2) ^ b
  theta : 3 ≤ w864701 k s * R
  w623496 : w300870 r n (w285131 k s) < R
  log : (k + 1 : ℝ) * Real.log ((w889255 r n k s + 2) * (k + 1)) + 2 ≤ w164545 k / k * R
  w395860 : (k + 2) ^ s * ((1 + (w300870 r n (w285131 k s) + 1) ^ r) + 4) ≤ R

def w744080 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k b R J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    w939216 (Fintype.card ι) (Fintype.card κ) (Fintype.card φ) s * n ≤ b → w077896 (Fintype.card ι) b n s k R →
    (∀ T : w673368, T.v855993 → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b → T.n = n → T.k = R → w555833 T J₀ Q) →
    w157367 ι κ φ n s k (max J₀ ((Q + 1) * R)) ((Q + 1) * R)

def w673936 : Prop := w846084.w158538 w300870 → w744080

def w209358 : Prop := ∀ r b k : ℕ, 1000 ≤ k → r ≤ k → 3 * r ≤ b → 1 ≤ b → w077896 r b 2 1 k (w486657 b k)

def w449540 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    w157367 (w735106.w056039 ι φ s) (w735106.w844196 κ φ s) φ n s (w735106.w093005 k) J₀ Q →
    v285448 ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1)

def w441922 : Prop := ∀ a N d : ℕ,
  w763284 d (Fin 5) (Fin 2) 2 1 (D.w040448 a N d) (shift a N d) ((w338964 a N d + 1 + 1) * w210927 a N d)

def w570219 : Prop := w338262 → w744080 → w209358 → w449540 → w872128 w949398 → w441922
end Calculus

section Field
open NumberField Polynomial D
open w357961.w080701 (w702044)

def w244772 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * w593161 G α β lam < w351061.ht t → (J₀ : ℝ) ≤ w351061.ht t →
    ∃ (J : ℝ) (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (w796490 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ w796490 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ w796490 * wt a l * J ∧ w796490 * wt a l ≤ 1 / 5) ∧
      (∀ i, (w687699 w452882 m0 i).totalDegree ≤ w040448 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((w687699 w452882 m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (w687699 w452882 m0 i) = 0) ∧
      v023688 (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * v989661 a N * w796490 : ℝ) + 1 / w040448 a N d ≤ (v989661 a N + 1 : ℕ) * (v023688 (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ v023688 M ≤ w040448 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ M → w040448 a N d < p →
        ∃ (α' β' : w702044 p) (w952561 : w387038 (w702044 p)), w977590 a N (w452882.map (MvPolynomial.map σ)) ∧
          w290340 a N ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866)) α' β' w952561 ∧
          MvPolynomial.eval ![0, 1] (v163401 ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866))
            (derivative ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866)))) ≠ 0 ∧
          MvPolynomial.eval ![w933866 (σ (z 0)), w933866 (σ (z 2))]
            (v163401 ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866))
              (derivative ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866)))) ≠ 0 ∧
          w933866 (σ (z 0)) ≠ 0 ∧ w933866 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (w687699 (w452882.map (MvPolynomial.map σ)) (σ m0) q) = 0

def w196867 : Prop := w452964 w316588 → w411758 w322994 → w244772 w183009

def w531254 : Prop := w244772 w183009 → w703221 → w376296 → w441922 →
  ∀ a N d, w371349 a N d (v739766 a N d) (shift a N d)
end Field

section w626514
def w771819 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → w210927 a N d ≤ (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ w735106.w093005 (w210927 a N d) ∧ 2 * w735106.w093005 (w210927 a N d) + 2 ≤ (15 * a * N * d) ^ 288
def w055358 : Prop := ∀ b R : ℕ, 52 ≤ b → (2 * b) ^ (7 * b) ≤ R → v008772 b 2 R ≤ R ^ (602 * b ^ 2)
def w423781 : Prop := 200 * w468998 2000 2 ^ 2 ≤ 11 * 10 ^ 25
def w580355 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → w183009 a N d ≤ (15 * a * N * d) ^ 40
def w444548 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
  v739766 a N d ≤ (15 * a * N * d) ^ (10 ^ 13 * d ^ 3) ∧ shift a N d ≤ (15 * a * N * d) ^ (10 ^ 38 * d ^ 3)
def w428501 : Prop := w771819 → w055358 → w423781 → w580355 → w444548
end w626514

def w405854 : Prop :=
  (∀ a N d, w371349 a N d (v739766 a N d) (shift a N d)) → w444548 → w567413
def w456801 : Prop := D.w652405 (fun _ m => m + 2) → w567413 → w096847
def w440143 : Prop := D.w479620 (fun N => 100 * (N + 1) ^ 6) → w567413 → w299014

end w439130.v849713
