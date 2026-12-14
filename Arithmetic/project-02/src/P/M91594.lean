import P.M02339
import P.M90662
import P.M51105

noncomputable section

open NumberField Height Module Polynomial w439130.V.w618655

namespace w439130.w705092.w374723
open v746865

def v534810 (P : ℕ → ℕ → ℝ → ℝ → Prop) (G : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → P d g (1 / (g + 1)) (G g)

def w073180 (P Q : ℕ → ℕ → ℝ → ℝ → Prop) : Prop := ∀ G G', Lift G G' → v534810 P G → v534810 Q G'

def w778835 (d : ℕ) : ℝ := 2 ^ (d + 2) ^ 3

def w290688 (d : ℕ) (ε B : ℝ) : Prop := ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    w905247 f α → w (q : K) ≤ v225305 w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * w570589 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def w771819 : Prop := ∀ (d : ℕ) (f : ℤ[X]), f ≠ 0 → f.natDegree = d →
  |(f.discr : ℝ)| ≤ w778835 d * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ w778835 d * size f) ∧
    (∀ α : Fin d → ℂ, w905247 f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ w778835 d * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ w778835 d * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def w235739 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ w778835 d * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def w632055 : Prop := ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ w778835 d * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def w243632 : Prop := w073180 w714344 w447128
def w555090 : Prop := w073180 w714344 fun d _ => w942343 d
def w447924 : Prop := w073180 w447128 fun d _ => w290688 d
def w076726 : Prop := w073180 (fun d _ => w290688 d) fun d _ => w928100 d
def w916510 : Prop := w073180 (fun d _ => w928100 d) fun d _ => w785182 d
def w068301 : Prop := w771819 → w073180 (fun d _ => w928100 d) fun d _ ε B => w425401 d ε B⁻¹
def w534528 : Prop := w771819 → w235739 →
  w073180 (fun d _ => w928100 d) fun d _ ε B => 3 ≤ d → w385284 d ε B
def w467741 : Prop := w771819 → w632055 →
  w073180 (fun d _ ε B => 3 ≤ d → w385284 d ε B) fun d _ ε B => 3 ≤ d → w571842 d ε B
def w998304 : Prop := w897473.w859600 → w897473.w259223 →
  w073180 w447128 fun d r ε B => ∀ m, m ∣ d → d < m * (d - 2) → w477382 d m r ε B
def w798426 : Prop :=
  w073180 (fun d _ ε B => 3 ≤ d → w571842 d ε B) fun d _ ε B => 3 ≤ d → ∀ m, 0 < m → w960420 d m ε B

end w439130.w705092.w374723
