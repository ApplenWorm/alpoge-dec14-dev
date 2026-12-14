module
public import P.M97412
public import P.M28577

@[expose] public section

namespace w439130.V.w052580
def w889265 : ℕ → ℕ := w618655.w126701 w329409.w647761
def w866020 : ℕ → ℕ := w618655.w126701 w329409.w068828
end w439130.V.w052580

noncomputable section
namespace w439130.V.w052580
open AlgebraicGeometry NumberField Module MvPolynomial w439130.V.w618655 w596018

def w354503 {k : Type} [Field k] [NumberField k] {V : w596018 k} {D : V.X.IdealSheafData} (g : ℕ)
    (d : V.w001041 D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ} (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  w260337 g d.v399641 (fun l => w667799 (T l)) ∧ N ≤ g ∧
    ∀ i, ∃ f : V.K, w913216 g (V.w335257 d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)

def w580344 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w596018 k) (D : V.X.IdealSheafData)
    (d : V.w001041 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    w628910 D → (∀ i, V.w670745 D a (ω i)) → a ≤ g → w354503 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), w223183 P V.coord y → w223183 P ω z → y 0 ≠ 0 →
        (w536890 (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.w371612 D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def w845069 : Prop := w580344 (w300917 G) fun g r L L₀ => L / r - L₀ + G (g + r)
def w259461 : Prop := w580344 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def w439647 : Prop := w179014 → w961652 → w089030 →
  ∀ G G', Lift G G' → v074912.v602443 G → w634834 G → w926538 G →
    (w329409.w891731 G → w845069 G') ∧ (w329409.w196772 G → w259461 G')
def w444175 : Prop := w353236 → ∀ G, w845069 G → w316916

def w688181 : Prop := (Computable w889265 ∧ w845069 w889265) ∧
  Computable w866020 ∧ w259461 w866020

end w439130.V.w052580
