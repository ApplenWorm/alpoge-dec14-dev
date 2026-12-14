import Mathlib
import P.M76433
import P.M41451
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {d : Type}
def w269166 (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, Over K (P.coeff n)
def w715725 (K : Subfield ℂ) (a : d → ℂ) (y : ℂ) : Prop := ∃ P, P ≠ 0 ∧ w269166 K P ∧ w634623 P a y = 0
def w180107 [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ w269166 K P ∧ ∀ᶠ w in 𝓝 a, w634623 P w (ψ w) = 0
def w879198 {n : Type} [Fintype d] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) (s : Finset d) (μ : d → s → (d → ℂ) → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
structure w024254 {G : ℕ} {m : Type} [Fintype m] [Fintype d] (U : w369767 G m) (w517287 : w541248 G → v460876 G ℂ)
    (Q : w273579 d (m ⊕ w768082 G × w768082 G)) (D : Set (d → ℂ)) (a : d → ℂ) (s : (d → ℂ) → w541248 G) (w656176 : (d → ℂ) → v460876 G ℂ)
    (A : v460876 G ℂ) : Prop where
  dom : IsOpen D ∧ Convex ℝ D ∧ a ∈ D
  w464246 : AnalyticOnNhd ℂ s D ∧ w906474 ℂ w656176 D
  w333840 : ∀ w ∈ D, w897359 U Q w (s w, fun x : w768082 G × w768082 G => w656176 w x.1 x.2) ∧ (w656176 w).det ≠ 0
  one : A * w656176 a = w517287 (s a)
end

def w178300 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e)) Γ
  (L : (e → ℂ) ≃L[ℂ] (e → ℂ)), w925139 h S Γ → w925139 h ((fun p : w052118 G d e => (p.1, p.2.1, L p.2.2)) '' S) Γ
def w793860 : Prop := ∀ (g r : ℕ) (m d : Type) [Fintype m] [Fintype d] [DecidableEq d] (U : w369767 (g + r) m) v1
  (C : w591428 U v1) Q (D : Set (d → ℂ)) a s w656176 A, w832396 U → v359527 U C → w024254 U C.w517287 Q D a s w656176 A →
    let c := fun w => A * w656176 w * (C.w517287 (s w))⁻¹
    let H := Submodule.span ℂ (Set.range fun i => v407895 c i a)
    w007618 c a → w598045 H → (∀ w ∈ D, ∀ j, v407895 c j w ∈ H) →
    ∃ (S : Set (w052118 (g + r) d (w768082 (g + r) × w768082 (g + r)))) (Γ : Subgroup (w467740 (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g),
      w402664 Q.h S Γ ∧ w560405 ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫 ∧
      (∀ w ∈ D, (w, s w, fun x : w768082 (g + r) × w768082 (g + r) => (A * w656176 w) x.1 x.2) ∈ S) ∧
      ∀ E : Submodule ℂ (w300491 (g + r)), (∀ x ∈ H, ev (sym (s a)) x ∈ E) → w228282.w457948 𝔩 (sym (s a)) ≤ Module.finrank ℂ E
def w064036 : Prop := w383021 → w810138.w468798.v739701 → w810138.w468798.w817818 → w643057 → w810138.w468798.v999912 → w178300 → w028416 → w099932 → w719271 → w576888 → w559638 → w313873 → w424917 → w793860
def w864617 : Prop := w966260 → w502376 → w447469 → w518247 → w065105 → w927262 → w810138.w468798.w971503 → w827510 → w525363 → w149117 → w694770 → w510082 → w793860 → w627678
def w827647 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : w369767 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : w273579 (Fin n) (m ⊕ Empty))
    (S : Set (w052118 G (Fin n) Empty)) (Γ : Subgroup (w467740 G)), Γ ≤ U.Γ ∧ w925139 Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, w897359 U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def w681391 : Prop := w971535 → w006284 → w810138.w468798.v739701 → w810138.w468798.w817818 → w980996 → w459039 → w931733 → w421781 → w827647
def w882953 : Prop := w101002 → w008834 → w701186 → w473844 → w490032 → w640159 → w673566 → w028416 → w827647 → w099932 → w178629 → w090886

def w620978 : Prop := w701186 → w314287 → w005369 → w640159 → v193248 → w673566 → w158082 → w613173 → w659764 → w588623

def w135584 : Prop := ∀ (d ι : Type) [Fintype ι] (K : Subfield ℂ) (P : ι → Polynomial (MvPolynomial d ℂ)),
  (∀ j, P j ≠ 0 ∧ w269166 K (P j)) → ∃ Q : w273579 d ι, Over K Q.h ∧ ∀ j, w269166 K (Q.P j) ∧ (∃ n, 0 < n ∧ P j ∣ Q.P j ^ n) ∧
    ∃ u v, w269166 K u ∧ w269166 K v ∧ u * Q.P j + v * Polynomial.derivative (Q.P j) = Polynomial.C Q.h
def w555082 : Prop := ∀ (d : Type) [Fintype d] [DecidableEq d] (K : Subfield ℂ) (a : d → ℂ), AlgebraicIndependent K a →
  ∃ 𝒩 : Subring ((d → ℂ) → ℂ), (∀ ψ, ψ ∈ 𝒩 ↔ w180107 K a ψ) ∧ (∀ t ∈ K, (fun _ => t) ∈ 𝒩) ∧ (∀ i, (fun w => w i) ∈ 𝒩) ∧
    ∀ ψ ∈ 𝒩, (∀ i, (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ 𝒩) ∧ (ψ a ≠ 0 → (fun w => (ψ w)⁻¹) ∈ 𝒩) ∧
      (ψ a = 0 → ∀ᶠ w in 𝓝 a, ψ w = 0) ∧
      ∀ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) → D (ψ a) = fderiv ℂ ψ a fun i => D (a i)
def w435718 : Prop := w135584 → w555082
def w805234 : Prop := ∀ (ι₁ ι₂ κ : Type) [Fintype ι₁] [Fintype ι₂] [Fintype κ] (K : Subfield ℂ) (x₁ : ι₁ → ℂ) (x₂ : ι₂ → ℂ)
  (y : κ → ℂ), ∃ (n₁ n₂ : ℕ) (a : Fin n₁ ⊕ Fin n₂ → ℂ), AlgebraicIndependent K a ∧ n₁ ≤ w836985 K x₁ + w836985 K x₂ ∧
    (∀ t, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range x₁ ∪ Set.range x₂)) t → w715725 K (a ∘ .inl) t) ∧ ∀ k, w715725 K a (y k)
def w486778 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ) (v : κ → ℂ)
  (P : Polynomial (MvPolynomial κ ℂ)), AnalyticAt ℂ x v → Function.Injective (fderiv ℂ x v) → ContinuousAt φ v → P ≠ 0 →
    w269166 K P → (∀ᶠ y in 𝓝 v, w634623 P (x y) (φ y) = 0) → IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range (x v))) (φ v)
def w735324 : Prop := w218678 → w486778
def w590907 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : w369767 G m) (f : w612121 G → m), v405171 U → ∀ v ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → ∃ ψ : w541248 G → w541248 G, AnalyticAt ℂ ψ (U.x v ∘ f) ∧
    ψ (U.x v ∘ f) = v ∧ ∀ᶠ z in 𝓝 (U.x v), z ∈ U.x '' U.Ω → U.x (ψ (z ∘ f)) = z
def w236278 : Prop := w490032 → w218678 → w590907
def w806635 : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (K : Subfield ℂ) (a : d → ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ),
  AlgebraicIndependent K a → (∀ i p q, w180107 K a fun w => ω i w p q) → ∃ s μ, w879198 ω a s μ ∧ ∀ i k, w180107 K a (μ i k)
def w344559 : Prop := w555082 → w806635
def w479606 : Prop := ∀ (d ι : Type) [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ξ : ι → (d → ℂ) → d → ℂ),
  AlgebraicIndependent K a → (∀ l i, w180107 K a fun w => ξ l w i) →
    (∀ ψ, w180107 K a ψ → (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) → ∀ ψ, AnalyticAt ℂ ψ a → (∃ D ∈ 𝓝 a, w305501 D ψ) →
      (∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def w362670 : Prop := w555082 → w479606
def v692238 : Prop := ∀ (d n ι : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (K : Subfield ℂ) (a : d → ℂ)
  (c : (d → ℂ) → Matrix n n ℂ) (D : ι → Derivation ℚ ℂ ℂ) s μ, AlgebraicIndependent K a → (∀ t, t ∈ K ↔ ∀ j, D j t = 0) →
    w906474 ℂ c {a} → (c a).det ≠ 0 → w879198 (v407895 c) a s μ → (∀ i k, w180107 K a (μ i k)) →
    (∀ j, w069117 ℂ c a (fun i => D j (a i)) = 0) → w007618 c a
def w734377 : Prop := w383021 → w555082 → w479606 → v692238
def w608831 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) a s μ, IsOpen D → IsPreconnected D → a ∈ D → w906474 ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ i p q, ∃ D' ∈ 𝓝 a, w305501 D' fun w => v407895 c i w p q) → w879198 (v407895 c) a s μ →
    (∀ i k, AnalyticAt ℂ (μ i k) a) → w007618 c a → w598045 (Submodule.span ℂ (Set.range fun i => v407895 c i a)) ∧
      ∀ w ∈ D, ∀ j, v407895 c j w ∈ Submodule.span ℂ (Set.range fun i => v407895 c i a)
def w918213 : Prop := w383021 → w851666 → w314287 → w494149 → w608831
def w101526 : Prop := ∀ G : ℕ, (∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (z : ℕ) (τ : w300491 G) (ω : d1 ⊕ d2 → v460876 G ℂ)
    (t : Fin z → d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → (∀ j, ∑ i, t j i • ω i = 0) →
    LinearIndependent ℂ (fun j => t j ∘ Sum.inl) → ∃ E : Submodule ℂ (w300491 G), Module.finrank ℂ E + z ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E) ∧
  ∀ (σ τ : w300491 G) (A y x : v460876 G ℂ), (A * y).det ≠ 0 → y.toBlocks₁₂ = σ * y.toBlocks₂₂ →
    (A * y).toBlocks₁₂ = τ * (A * y).toBlocks₂₂ → ev σ x = 0 → ev τ (A * x * A⁻¹) = 0
def w700540 : Prop := ∀ (G : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : w369767 G m) v1 (C : w591428 U v1) (K : Subfield ℂ) (𝒢 : Set (MvPolynomial m ℂ)) (a : d1 ⊕ d2 → ℂ) (σ : w541248 G)
  (y : v460876 G ℂ), ∀ v ∈ U.Ω, v405171 U → v359527 U C → 𝒢.Finite → (∀ P ∈ 𝒢, Over K P) → w067645 U (Ideal.span 𝒢) →
    AlgebraicIndependent K a → (∀ p, w715725 K (a ∘ .inl) (σ p)) → (∀ j, w715725 K (a ∘ .inl) (U.x v j)) →
    (∀ i j, w715725 K a (y i j)) → y.det ≠ 0 → y.toBlocks₁₂ = sym σ * y.toBlocks₂₂ →
    ∃ Q D s w656176, w024254 U C.w517287 Q D a s w656176 (C.w517287 v * y⁻¹) ∧ s a = v ∧ w656176 a = y ∧ (∀ j, w269166 K (Q.P j)) ∧
      (∀ j, w180107 K a fun w => U.x (s w) j) ∧ (∀ z, (∀ i, z (.inl i) = 0) → fderiv ℂ s a z = 0) ∧
      (∀ i p q, w180107 K a fun w => v407895 (fun w => w656176 w * (C.w517287 (s w))⁻¹) i w p q) ∧
      (∀ i, ev (sym σ) (v407895 (fun w => w656176 w * (C.w517287 (s w))⁻¹) (.inr i) a) = 0) ∧
      ∀ δ : Derivation ℚ ℂ ℂ, (∀ t ∈ K, δ t = 0) → y.map δ = y * ∑ k, δ (U.x v (C.f k)) • C.B k v →
        w069117 ℂ (fun w => w656176 w * (C.w517287 (s w))⁻¹) a (fun i => δ (a i)) = 0
def w283148 : Prop := w383021 → w851666 → w810138.w468798.v458626 → w677466 → w827510 → w135584 → w555082 → w590907 → w700540
def w416652 : Prop := v972529 → w997614 → w867821 → w008834 → w573018 → w149117 → w122004 → w078078 → w101002 → w701186 → w314287 → w694770 → w856818 → w178629 → w510082 → w793860 →
  w555082 → w805234 → w486778 → w806635 → v692238 → w608831 → w101526 → w700540 → w152808

end w228282.w468798
