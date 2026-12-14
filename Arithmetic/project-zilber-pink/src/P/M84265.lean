import Mathlib
import P.M59757
set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w279442 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsPreconnected S → ∀ F F' : w052118 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def w172869 : Prop := w980996 → w279442
def w459039 : Prop := ∀ (m d : Type) [Fintype m] [Fintype d] (Z : Set (m → ℂ)) (i : d → m) (Q : w273579 d m),
  w804539 Z (fun z => z ∘ i) → (∀ z ∈ Z, ∀ j, w634623 (Q.P j) (z ∘ i) (z j) = 0) →
    ∀ w, MvPolynomial.eval w Q.h ≠ 0 →
      ∃ z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z), z ∘ i = w
def w367924 : Prop := ∀ (m : Type) [Fintype m] (n : ℕ) (P : Ideal (MvPolynomial m ℂ)) (i : Fin n → m), P.IsPrime →
  w804539 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, w073487 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) →
    (∀ f, f ∉ P → ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.eval z f = 0 → MvPolynomial.eval (z ∘ i) R = 0) ∧
    ∀ q : Fin (n + 1) → MvPolynomial m ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ MvPolynomial.aeval q R ∈ P
def w931733 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : w369767 g m) (Q : w273579 d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, w634623 (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (w579066 : d → ℂ) (σ : (d → ℂ) → v996760 g Empty), AnalyticAt ℂ σ w579066 ∧
      ∀ᶠ w in 𝓝 w579066, w897359 U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def w181639 : Prop := w183544 → w121584 → w931733
def w421781 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : w369767 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (w052118 g (Fin n) Empty)) (Γ : Subgroup (w467740 g)), P.IsPrime →
    w804539 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, w073487 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → w925139 h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def w502435 : Prop := w666576 → w367924 → w421781
def w249831 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : w369767 g m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ)
    (S : Set (w052118 g (Fin n) Empty)) (Γ : Subgroup (w467740 g)), Γ ≤ U.Γ ∧ w925139 h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def w550060 : Prop := w971535 → w006284 → v739701 → w817818 → w980996 → w459039 → w931733 → w421781 → w249831
def w255218 : Prop := ∀ (g M : ℕ) (c₀ : w529675 g M) (T : Finset (w529675 g M)), T.card = 4 ^ g →
  (∀ f : MvPolynomial (Option (w529675 g M)) ℂ, ∃ F ∈ w500648 M, ∀ v ∈ w624951 g,
    (F (sym v) ≠ 0 ↔ v ∈ w131897 M c₀ T ∧ MvPolynomial.eval (w598970 M c₀ T v) f ≠ 0)) ∧
  ∀ F ∈ w500648 M, ∃ f : MvPolynomial (Option (w529675 g M)) ℂ, ∀ v ∈ w131897 M c₀ T,
    (F (sym v) = 0 ↔ MvPolynomial.eval (w598970 M c₀ T v) f = 0)
def w590838 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ W : Set (w300491 g), w989219 (w500648 M) W →
  (∃ v ∈ w131897 M c₀ T, sym v ∈ W) → ∃ P : Ideal (MvPolynomial (Option (w529675 g M)) ℂ), P.IsPrime ∧
    MvPolynomial.zeroLocus ℂ P ⊆ w598970 M c₀ T '' w131897 M c₀ T ∧
    ∀ v ∈ w131897 M c₀ T, (w598970 M c₀ T v ∈ MvPolynomial.zeroLocus ℂ P ↔ sym v ∈ W)
def w545117 : Prop := w153466 → w255218 → w590838
def w553124 : Prop := w089537 → w153466 → w490032 → w964836 → v773960 → w255218 → w590838 → w249831 → w279442 → w776300 → w749681 → w810138.v286093

theorem w986600 (w441847 : w089537) (fill : w666576) (w367541 : w153466) (w345179 : w490032) (w513187 : w964836) (w066881 : v773960) (mon : w776300) (w983705 : w749681)
    (w711191 : w971535) (w958031 : w006284) (c1 : v739701) (w191430 : w121584) (w649652 : w183544) (w712515 : w817818) (w519286 : w980996) (w278846 : w172869) (f1 : w459039)
    (f2 : w367924) (w207706 : w181639) (w816711 : w502435) (w954059 : w550060) (w337210 : w255218) (w182488 : w545117) (w548667 : w553124) : w810138.v286093 :=
  w548667 w441847 w367541 w345179 w513187 w066881 w337210 (w182488 w367541 w337210) (w954059 w711191 w958031 c1 w712515 w519286 f1 (w207706 w649652 w191430) (w816711 fill f2)) (w278846 w519286) mon w983705
end w810138.w468798
