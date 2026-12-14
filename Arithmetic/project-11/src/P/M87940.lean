import P.M97649
import P.M02387
import P.M95459
import P.M44798
import P.M21353
import P.M82765

namespace w403962.w180618
open w439130
open D E

def w183009 : ℕ → ℕ → ℕ → ℕ := w897473.w562881 w897473.w322994
def w210927 (a N d : ℕ) : ℕ := w693281.w713114 (w897473.w231904
    a N d)

end w403962.w180618

noncomputable section
namespace w403962.w180618
open w439130
open E w357961 w357961.w560388.w846893

section Field
open NumberField Polynomial D
open w357961.w080701 (w702044)

def w244772 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * w897473.w255201 G α β lam < w351061.ht t → (J₀ : ℝ) ≤
        w351061.ht t →
    ∃ (J : ℝ) (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (w796490 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ w796490 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ w796490 * w897473.w303618 a l * J ∧ w796490 *
          w897473.w303618 a l ≤ 1 / 5) ∧
      (∀ i, (w897473.w611698 w452882 m0 i).totalDegree ≤ w897473.w231904 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((w897473.w611698 w452882 m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (w897473.w611698 w452882 m0 i) = 0) ∧
      v023688 (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * w897473.w687239 a N * w796490 : ℝ) + 1 / w897473.w231904 a N d ≤
          (w897473.w687239 a N + 1 : ℕ) * (v023688 (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ v023688 M ≤ w897473.w231904 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ M →
          w897473.w231904 a N d < p →
        ∃ (α' β' : w702044 p) (w952561 : w387038 (w702044 p)), w897473.w603371 a N (w452882.map
            (MvPolynomial.map σ)) ∧
          w897473.w037869 a N ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map
              w897473.w186276)) α' β' w952561 ∧
          MvPolynomial.eval ![0, 1] (v163401 ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map
              w897473.w186276))
            (derivative ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map
                w897473.w186276)))) ≠ 0 ∧
          MvPolynomial.eval ![w897473.w186276 (σ (z 0)), w897473.w186276 (σ (z 2))]
            (v163401 ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w897473.w186276))
              (derivative ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map
                  w897473.w186276)))) ≠ 0 ∧
          w897473.w186276 (σ (z 0)) ≠ 0 ∧ w897473.w186276 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (w897473.w611698 (w452882.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Field

section w626514
def w771819 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → w210927 a N d ≤
    (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ w089526.w871630 (w210927 a N d) ∧
      2 * w089526.w871630 (w210927 a N d) + 2 ≤ (15 * a * N * d) ^ 288
def w580355 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → w183009 a N d ≤
    (15 * a * N * d) ^ 40
end w626514

end w403962.w180618
