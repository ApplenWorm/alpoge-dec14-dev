import P.M97374
import P.M33288

set_option autoImplicit false
noncomputable section
namespace w872523
open w630365 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open w595962 (w683817 v589840 w633309)
open w810138.w645496 (w870640)

variable {K : w186652}
abbrev w691979 (A : w864268 K) : w807688.w589644 K := ⟨A.X, A.grp, A.proper, A.integral⟩
def w670872 (s : v419327 K) : w807688.v419327 K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, m⟩⟩
variable {A B : w864268 K} {g g' : ℕ}
def Real (e : v864631 →+* ℂ) (Φ : w196953 A g) : Prop := ∃ F : w683817 (w691979 A) e g, Φ.L.j = F.complex ∧
  (∀ s, (Φ.L.ρ s).map Subtype.val = F.law (w670872 s)) ∧
    ∀ (n : ℕ+) (m : v589840 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom
def w178482 {e : v864631 →+* ℂ} (F : w683817 (w691979 A) e g) (F' : w683817 (w691979 B) e g')
    (φ : w807688.w207321 (w691979 A) →+ w807688.w207321 (w691979 B)) (a : Matrix (v589840 g') (v589840 g) ℤ) : Prop :=
  ∀ P (x : v589840 g → ℝ), w807688.w300491.map (w691979 A) e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
    w807688.w300491.map (w691979 B) e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((v930430 ℝ a *ᵥ x) i : ℂ))

def w846000 : Prop := v973332 fun A _ => ∀ e, ∃ Φ : w196953 A A.v931964, Real e Φ
def w316072 : Prop := ∀ (K : w186652) [NumberField K], ∃ χ, ∀ (A : w864268 K) e g (Φ : w196953 A g), Real e Φ → w704041 χ Φ.L
def w013658 : Prop := v973332 fun A B => ∀ e g g' (F : w683817 (w691979 A) e g) (F' : w683817 (w691979 B) e g'),
  (∀ a, v930430 ℝ a * F.complex = F'.complex * v930430 ℝ a → ∃ φ, w633309 φ ∧ w178482 F F' φ a) ∧
    ∀ φ, w633309 φ → ∃ a, v930430 ℝ a * F.complex = F'.complex * v930430 ℝ a ∧ w178482 F F' φ a
def w905015 : Prop := v973332 fun A B => ∀ e g g' (Φ : w196953 A g) (Φ' : w196953 B g'), Real e Φ → Real e Φ' → w496948 Φ.L Φ'.L
def w674062 : Prop := v973332 fun A B => ∀ e g g' (Φ : w196953 A g) (Φ' : w196953 B g'), Real e Φ → Real e Φ' →
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)
def w611709 : Prop := v973332 fun A B => ∀ e g g' (Φ : w196953 A g) (Φ' : w196953 B g') u u', Real e Φ → Real e Φ' → w907039 u → w907039 u' →
  Dual (Φ.up u) (Φ'.up u') (Hom Φ.L Φ'.L ⊥)
def w907607 : Prop := v973332 fun {K} _ A _ => ∀ e g (Φ : w196953 A g) R, Real e Φ → w299695.w524132 R → g ≤ R → ∃ k : w870640,
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ w299695.E 1 R * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
    ∀ k', k ≤ k' → ∀ r : w409063 k' →* v419327 K, v949032 e r → w704268 k' (Φ.L.v663963 r)
def w453472 : Prop := v973332 fun {K} _ A _ => ∀ σ, (∃ e : v864631 →+* ℂ, e.comp (algebraMap K _) = σ) ∧ (∃ Λ, A.w248542 σ Λ) ∧
  ∀ e g (Φ : w196953 A g) Λ, Real e Φ → A.w248542 (e.comp (algebraMap K _)) Λ → ∃ P, v359387 Λ P Φ.L.j

end w872523
