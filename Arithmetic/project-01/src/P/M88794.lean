import Mathlib
import P.M24072
set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w989819 : Prop := ∀ (p : Type) [Fintype p] [DecidableEq p] (Λ : Submodule ℤ (p → ℤ)),
  ∃ (r : ℕ) (B : Matrix p (Fin r) ℤ), (∀ b, b ∈ Λ ↔ ∃ c, b = B *ᵥ c) ∧
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec ∧
    ∀ M M' : Matrix p p ℤ, M * M' = 1 → (∀ b ∈ Λ, M *ᵥ b ∈ Λ ∧ M' *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, M * B = B * C ∧ C.det ^ 2 = 1
structure w969028 {g : ℕ} (φ : w541248 g → ℝ) : Prop where
  w464246 : AnalyticOnNhd ℝ φ (w624951 g)
  sub : ∀ (τ : ℂ → w541248 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ w624951 g → 0 ≤ w183201 (fun z => φ (τ z)) u
  w609506 : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ w624951 g, ∀ X : ℝ, 2 ≤ X → (∀ i j, |w990159 v i j| ≤ X) → φ v ≤ C * Real.log X
def w053411 : Prop := ∀ (g : ℕ) (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (R : w286859 g p) (B : Matrix p r ℝ), Function.Injective B.mulVec →
    w969028 (fun v => w544925 (w061024 R.Hp (w990159 v)) B) ∧
    ∀ (τ : ℂ → w541248 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ w624951 g →
      w183201 (fun z => w544925 (w061024 R.Hp (w990159 (τ z))) B) u = 0 →
      ∃ C : Matrix r r ℝ, R.w832235 (w069117 ℝ (fun z => w990159 (τ z)) u 1) * B = B * C
def w459334 : Prop := w383021 → w710860 → v575289 → w053411
def w957915 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ (g' : ℕ) (X : w949109 S Γ g'), ∀ φ : w541248 g' → ℝ, w969028 φ →
    (∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v) → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f v017302 →
    (∀ u ∈ v017302, MvPolynomial.eval (f u) h ≠ 0) → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im →
      ∀ q, (f u, q) ∈ S → φ (X.pr q.1) ≤ C + C * Real.log u.im
def w767361 : Prop := w490032 → w526187 → w513889 → w957915
def w574863 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → S.Nonempty →
    ∀ (g' : ℕ) (X : w949109 S Γ g'), ∀ φ : w541248 g' → ℝ, w969028 φ →
    (∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v) →
    ∃ c : ℝ, ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c
def w724658 : Prop := w106873 → v952115 → w957915 → w574863
def w168754 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ →
    ∀ (g' : ℕ) (X : w949109 S Γ g'), ∀ (φ : w541248 g' → ℝ) (c : ℝ), ContinuousOn φ (w624951 g') →
    (∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v) →
    (∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c) →
    ∃ w579066 σ, AnalyticAt ℂ σ w579066 ∧ ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ S ∧ φ (X.pr (σ w).1) = c
def w399984 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsPreconnected S →
    ∀ (g' : ℕ) (X : w949109 S Γ g'), ∀ L : Submodule ℝ (v460876 g' ℝ),
    (∃ w579066 σ, AnalyticAt ℂ σ w579066 ∧ ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ S ∧
      ∀ z : d → ℂ, w069117 ℝ (fun y => w990159 (X.pr (σ y).1)) w z ∈ L) →
    ∀ p ∈ S, ∀ p' ∈ S, w990159 (X.pr p.2.1) - w990159 (X.pr p'.2.1) ∈ L
def w186610 : Prop := w710860 → w980996 → w399984
def w961996 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : w949109 S Γ g'), ∀ (p : Type) [Fintype p] [DecidableEq p] (R : w286859 g' p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ,
      R.w832235 (w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1)) *ᵥ (fun i => (b i : ℝ)) ∈
        Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def w593875 : Prop := w710860 → w989819 → w053411 → w574863 → w168754 → w399984 → w961996
def w059217 {g : ℕ} (Γ : Subgroup (w467740 g)) (a : v460876 g ℝ) : Prop :=
  ∃ (s : Finset (w467740 g)) (c : w467740 g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧
    ∀ b : v460876 g ℝ, a * b - b * a = ∑ γ ∈ s, c γ • w919917 ℝ γ b
def w186441 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : w949109 S Γ g'), ∀ q ∈ S, ∀ q' ∈ S,
      w059217 X.π.range (w990159 (X.pr q.2.1) - w990159 (X.pr q'.2.1))
def w072058 : Prop := w522359 → w018692 → w961996 → w186441

def w542447 : Prop := ∀ (g : ℕ) (U : Set (v460876 g ℚ)) (a : v460876 g ℝ),
  a ∈ w600514 U ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U
def w344513 : Prop := ∀ (g : ℕ) (Γ : Subgroup (w467740 g)) (a : v460876 g ℝ) (l : ℝ →ₗ[ℚ] ℚ),
  (w059217 Γ a → w306318 ℚ Γ (a.map l)) ∧ (w522554 a → w522554 (a.map l))
def w455217 : Prop := ∀ (g : ℕ) (Γ : Subgroup (w467740 g)),
  (∃ L : LieSubalgebra ℚ (v460876 g ℚ), ∀ a, a ∈ L ↔ w522554 a ∧ w306318 ℚ Γ a) ∧
  ∀ a, w306318 ℚ Γ a → w306318 ℝ Γ a ∧ w306318 ℂ Γ a
def w709517 : Prop := ∀ (g : ℕ) (𝔫 : LieSubalgebra ℚ (v460876 g ℚ)),
  (∀ a ∈ w600514 (𝔫 : Set (v460876 g ℚ)), ∀ b ∈ w600514 (𝔫 : Set (v460876 g ℚ)),
    a * b - b * a ∈ w600514 (𝔫 : Set (v460876 g ℚ))) ∧
  ((∀ a ∈ 𝔫, w522554 a) → ∀ a ∈ w600514 (𝔫 : Set (v460876 g ℚ)), w522554 a)
def w207249 : Prop := w585370 → w710860 → w186441 → w542447 → w344513 → w455217 → w776300
def w800264 : Prop := ∀ (g : ℕ) (J : v460876 g ℝ) (L : Submodule ℝ (v460876 g ℝ)), w196211 J → (∀ a ∈ L, w522554 a) →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → v645707 J L → L ⊓ pp J ≤ w162415 (L : Set (v460876 g ℝ))
def w495294 : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (s : Set X) (J : X → v460876 g ℝ)
  (L : Submodule ℝ (v460876 g ℝ)), IsPreconnected s → ContinuousOn J s →
    (∀ x ∈ s, J x * J x = -1 ∧ v645707 (J x) L) → ∀ x ∈ s, ∀ y ∈ s,
      Module.finrank ℝ ↥(L ⊓ pp (J x)) = Module.finrank ℝ ↥(L ⊓ pp (J y))
def w380645 : Prop := ∀ (g : ℕ), ∀ τ ∈ w499241 g, ∀ (L : Submodule ℝ (v460876 g ℝ)) (E : Submodule ℂ (w300491 g)),
  L ≤ pp (w473444 τ) → (∀ a ∈ L, ev τ (a.map ofReal) ∈ E) → Module.finrank ℝ L ≤ 2 * Module.finrank ℂ E
def w645978 : Prop := w585370 → w380645
def w771673 : Prop := ∀ (g : ℕ) (J : v460876 g ℝ) (L : Submodule ℝ (v460876 g ℝ)), J * J = -1 →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → v645707 J L →
    v645707 J ((L ⊓ pp J) ⊔ w162415 ((L ⊓ pp J : Submodule ℝ _) : Set (v460876 g ℝ))) ∧
    ∀ b ∈ L, v645707 b ((L ⊓ pp J) ⊔ w162415 ((L ⊓ pp J : Submodule ℝ _) : Set (v460876 g ℝ)))
def w749681 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : w949109 S Γ g'), ∀ 𝔫, w351462 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∀ p ∈ S, ∀ 𝔪 : LieSubalgebra ℚ (v460876 g' ℚ),
      w600514 (𝔫 : Set (v460876 g' ℚ)) ⊓ pp (w990159 (X.pr p.2.1)) ≤ w600514 (𝔪 : Set (v460876 g' ℚ)) → 𝔫 ≤ 𝔪
def w764685 : Prop := w585370 → w710860 → w507425 → w399984 → w709517 → w495294 → w771673 → w749681

theorem w463301 (u1 : w383021) (w780697 : w144152) (w630743 : w585370) (w367541 : w153466) (w345179 : w648663) (w030712 : w428749) (w437510 : w134850) (w437290 : w980366)
    (hs : w018692) (w286481 : w964236) (w456038 : w423534) (w077900 : w849272) (w475049 : w285108) (w355960 : w946119) (w303567 : w962431) (w649652 : w183544)
    (w258432 : w526327) (w519286 : w651484) (w909598 : w693615) (w684294 : w673058) (w958800 : w989819) (w950748 : w459334) (w617679 : w767361)
    (w733111 : w724658) (w216616 : w168754) (w036782 : w186610) (w824431 : w593875) (w353047 : w072058) (w836210 : w542447) (w477311 : w344513)
    (w350338 : w455217) (mon : w207249) : w776300 :=
  have w294640 := w030712 u1 w630743 w367541
  mon w630743 w294640 (w353047 (w437290 u1 w630743 w367541 w294640 (w437510 u1 w630743 w294640)) hs
    (w824431 w294640 w958800 (w950748 u1 w294640 (w456038 u1 (w780697 u1) w286481))
      (w733111 (w258432 w649652) (w475049 w077900) (w617679 (w345179 u1) (w684294 (w345179 u1) (w909598 (w345179 u1))) (w303567 w355960))) w216616
      (w036782 w294640 (w519286 (w345179 u1))))) w836210 w477311 w350338
end w810138.w468798
