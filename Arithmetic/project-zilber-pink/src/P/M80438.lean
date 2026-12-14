import P.M47861
import P.M89826

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 Matrix MvPolynomial
open w933418 (w940399 w277309 v083616 v159054)
variable (F : ℕ → ℕ) (S : w911996)
def w388470 : Prop := w133799 fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E ∧ w413139 m R m g) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ j, ∀ f ∈ T.v062926 m.Γ, T.v593690 j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.v062926 m.Γ, T.v593690 j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0
def w415370 : Prop := ∀ (D : w063846) c R, w224615 D R → c ∈ D.X → w436018 ℝ R c → ∃ s : Finset (w473129 D.n), s.card ≤ F R ∧ (∀ a ∈ s, a ∈ D.w499190 3 ∧ w421579 (F R) a) ∧
  w912200 (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → w940399 D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * v083616 g⁻¹ * v083616 (w277309 a.1) * D.pm c +
    (1 - D.pm c) * v083616 g⁻¹ * v083616 (w277309 a.1) * (1 - D.pm c)).det = 1
def w730034 : Prop := w133799 fun T m R => ∀ (x : Fin (T.n + 1) → T.R) f, (∀ b, v785579 m R (x b)) → AlgebraicIndependent w340002 x →
  (∀ i, IsIntegral (Algebra.adjoin w340002 (Set.range x)) (m.z i)) → v785579 m R f → ∃ q : Polynomial (MvPolynomial (Fin (T.n + 1)) w340002),
    q.Monic ∧ Irreducible q ∧ q.natDegree ≤ F R ∧ (∀ i, v071449 (F R) (q.coeff i)) ∧ q.eval₂ (aeval x : _ →ₐ[w340002] T.R) f = 0
def w514878 : Prop := w133799 fun T m R => ∀ f, v785579 m R f → (T.w868153 f).natDegree ≤ R ∧ (∀ j, v785579 m (F R) ((T.w868153 f).coeff j)) ∧
  (f ∈ T.v062926 m.Γ → ∃ P : MvPolynomial m.κ w340002, v071449 (F R) P ∧ f = aeval m.z P ∧ ∀ j, T.v593690 j f → P.IsHomogeneous j)
def w017648 : Prop := w133799 fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R) (ξ : T.X), ∀ j ≤ R, Fintype.card ι ≤ R → v893965 ξ →
  (∀ i, u i ∈ T.v062926 m.Γ ∧ T.v593690 j (u i) ∧ ∀ l, w816339 ℂ R (w594299 m ξ) (T.ev ξ (u i) / T.ev ξ (u l))) → (∀ x, ∃ i, T.ev x (u i) ≠ 0) →
    ∃ c : w340002, c ≠ 0 ∧ ∀ i, w467740 m (F R) (c • u i)
def w853321 : Prop := ∀ (D : w063846) M R y, w224615 D R → v080436 M R → D.w296332 y → w436018 ℝ R y → ∀ i j, w123946 (F R) ((S.C D).θ M y i / (S.C D).θ M y j)

end w399838.M
