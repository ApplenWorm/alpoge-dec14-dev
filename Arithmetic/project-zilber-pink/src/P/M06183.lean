import P.M23102
import P.M35247
import P.M89331
import P.M03304
import P.M38827

set_option autoImplicit false
noncomputable section
namespace w399838.w624951
open Matrix MvPolynomial w581521 w581521.w063846 w581521.H w693945
open w581521.w624951 hiding w123946
open w399838.H (Le)
open w399838.w561525 (w145145 w119390 w309431)
open w810138.w250134 (w153745 w059768)
open w581521.v783488 (w122178)
open w581521.v783488.w505966 (w683382)
open w581521.w964983.P (w902096)
open scoped IntermediateField
abbrev w579530 := w581521.N.w334136.w224615
def w871030 (R : ℕ) : w870640 := .adjoin ℚ {z | w123946 R z}
def w261621 (K : w870640) (R : ℕ) : Prop := FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ R ∧
  ∃ d ≤ R, 0 < d ∧ ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | w579530 K d ω}

def w225665 : Prop := ∀ R, w524132 R → w261621 (w871030 R) (A 9 R) ∧ IsGalois ℚ (w871030 R) ∧ (∀ z, w123946 R z → w579530 (w871030 R) (R + 1).factorial z) ∧
  ∃ θ, w123946 (A 1 R) θ ∧ IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = w871030 R
def w687109 : Prop := ∀ R (f : Polynomial ℤ), w524132 R → f.natDegree ≤ R → (∀ i, |f.coeff i| ≤ R) → f.Monic → 0 < f.natDegree →
  Le R 30 (w236842 fun h : w888092 ∧ f.Monic ∧ 0 < f.natDegree ∧ (f.map (Int.castRingHom ℚ)).Separable => h.1 f h.2.1 h.2.2.1 h.2.2.2)
def w895011 : Prop := w407817 fun Ω _ _ N w608293 => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → Ω) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ) (K : w870640) (R d : ℕ), w524132 R → w261621 K R → Fintype.card ι + n + N ≤ R →
  0 < d → d ≤ R → (P.totalDegree ≤ R ∧ ∀ t r, (Q t r).totalDegree ≤ R) → (∀ ν, w579530 K d (P.coeff ν) ∧ ∀ t r, w579530 K d ((Q t r).coeff ν)) →
  w579530 K d l → (∀ a, w579530 K d (Λ a) ∧ ∀ r, w579530 K d (w608293.w324956 [a] (G (b r)))) → (∀ t, w579530 K d (w608293.ev (G t))) → w608293.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * w608293.d a (G t) = ∑ r, aeval G (Q t r) * w608293.d a (G (b r))) →
  (∀ w r, w608293.w324956 w (G (b' r)) = l * (w.map Λ).prod * w608293.w324956 w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : w427199 n ℂ) - of fun r s => w608293.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  Le R 40 fun c => ∀ M, w581521.N.w117227 K (w608293.w515110 G M) (2 ^ (M + 2) ^ c)
def w846463 : Prop := w407817 fun Ω _ _ N w608293 => IsDomain Ω → w608293.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → Ω) (I : Fin (N + 1) → κ) R, w524132 R →
  Fintype.card κ + N ≤ R → w608293.ev (w608293.w874362 (φ ∘ I)).det ≠ 0 → (∀ a, ∃ e ≤ R, ∃ P : MvPolynomial (Option (Fin (N + 1))) ℂ, P ≠ 0 ∧
    P.IsHomogeneous e ∧ aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  Le R 30 fun c => ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → w608293.Flat (c * e) (aeval φ P) → aeval φ P = 0
def w475849 : Prop := ∀ R K r, w524132 R → w261621 K R → r ≤ R → Le R 30 (w236842 fun h : w581521.w624951.w475849 ∧ FiniteDimensional ℚ K => h.1 K r h.2)
def w159975 : Prop := ∀ R K N k, w524132 R → N + k ≤ R → Le R 30 (w236842 fun h : w581521.w624951.w159975 => h K N k)

def w878822 : Prop := ∀ (R N : ℕ) (J W : w427199 (N + 1) ℂ) (T : w427199 N ℂ), w524132 R → N < R → (∀ i j, w123946 R (J i j)) → (∀ i, w123946 R (W i 0)) → W.det ≠ 0 →
  J * W = W * w683382 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : w427199 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, w123946 (A 30 R) (Λ a)) ∧ ∀ i j, w123946 (A 30 R) ((W * w683382 1 0 P) i j)
def w915899 {κ : Type} (Z : (κ → ℂ) → Prop) : Prop := ∀ p, Z p → ∀ s : ℂ, s ≠ 0 → Z (s • p)
def w243048 : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (Z : (κ → ℂ) → Prop) (u : τ → κ) R, w524132 R → Fintype.card κ + Fintype.card τ ≤ R →
  w671894 R Z → w915899 Z → (∃ P ≠ 0, ∀ p, Z p → eval (p ∘ u) P = 0) → Le R 20 fun e => ∃ P ≠ 0, P.IsHomogeneous e ∧ ∀ p, Z p → eval (p ∘ u) P = 0
def w902212 : Prop := ∀ (σ : Type) [Fintype σ] (𝓕 : Set ((σ → ℂ) → ℂ)) (g : (σ → ℂ) → ℂ) R, w524132 R → Fintype.card σ ≤ R →
  (∀ f ∈ insert g 𝓕, w704041 ℂ R f) → (∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) →
  ∀ O : ValuationSubring ℂ, O.valuation ((A 9 R).factorial : ℂ) = 1 → ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) →
    O.valuation (g x) < 1
def w808467 {Ω ι : Type} [CommRing Ω] [Algebra ℂ Ω] {N : ℕ} (w608293 : w581521.w624951.w580425 Ω N) (G : ι → Ω) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := w608293.ev (aeval G P) = 1 ∧ ∀ t, aeval G P * G t = ∑ r, aeval G (Q t r) * G (b r) ∧
  ∀ a, aeval G P * w608293.d a (G t) = ∑ r, aeval G (Q t r) * w608293.d a (G (b r))
def w978595 : Prop := w407817 fun Ω _ _ N w608293 => IsDomain Ω → ∀ (ι : Type) [Fintype ι] (G : ι → Ω) (b : Fin (N + 1) → ι) (Z : (ι → ℂ) → Prop) R j P Q,
  w524132 R → Fintype.card ι + N + j < R → w671894 R Z → w915899 Z →
  (∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → (aeval G f = 0 ↔ ∀ p, Z p → eval p f = 0)) → (w608293.w874362 (G ∘ b)).det ≠ 0 →
  (∀ t, ∃ e, ∃ f : MvPolynomial (Option (Fin (N + 1))) ℂ, f ≠ 0 ∧ f.IsHomogeneous e ∧ aeval (fun o : Option _ => G (o.elim t b)) f = 0) →
  (∀ t, w123946 R (w608293.ev (G t))) → (P.IsHomogeneous j ∧ ∀ t r, (Q t r).IsHomogeneous j) → w808467 w608293 G b P Q →
  ∃ P' Q', (v071449 (A 40 R) P' ∧ ∀ t r, v071449 (A 40 R) (Q' t r)) ∧ w808467 w608293 G b P' Q'

def v593690 {n : ℕ} (K : w870640) (q : ℕ) (α g : w427199 n ℚ) : Prop := ∀ v (μ : ℂ), v083616 α *ᵥ v = μ • v → ∃ l, w579530 K q l ∧ v083616 g *ᵥ v = l • v
def w042715 (D : w063846) (y : w295602 D.n ℝ) := w236842 fun h : w192675 ∧ D.w296332 y => h.1 D y h.2
def w713214 (D : w063846) (y : w295602 D.n ℝ) (K : w870640) (α : w427199 D.n ℚ) (N₀ c : ℕ) : Prop := ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, w387423 D q g ∧ (v481252 D g y = y ∧ v593690 K q α g) ∧ ∀ i j,
      O.valuation ((v083616 g * (D.v132842 y).map σ : w427199 D.n ℂ) i j) < 1 ∧ ((1 - (D.v132842 y).map σ) * v083616 g⁻¹ : w427199 D.n ℂ) i j ∈ O
def w033972 : Prop := ∀ D R y N₀, w224615 D R → w145145 D R y → 0 < N₀ → N₀ ≤ R → ∃ α, (Le R 80 fun q => 0 < q ∧ w387423 D q α) ∧ w599178 (A 80 R) α ∧
  w042715 D y α ∧ Le R 80 (w713214 D y (w871030 R) α N₀)
def w811879 : Prop := ∀ D R, ∀ y ∈ D.X, w224615 D R → w317122 D 3 R → w436018 ℝ R y → Le R 60 fun N₀ => ∃ Δ,
  w265926 (fun h : w581521.H.w811879 ∧ y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (D.v132842 y i j) => h.1 D y h.2.1 h.2.2) N₀ Δ

def w767558 {κ : Type} (D : w063846) (θ : w295602 D.n ℝ → κ → ℂ) (p : κ → ℂ) : Prop := ∃ x ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ p = s • θ x
section
variable {D : w063846} (C : D.v410370) (c : w122178 D) (k R : ℕ)
def w376745 (z : ℂ) : Prop := z ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous ((c.N + 1) * k + 1) ∧
  (∀ ν, w123946 R (Q.coeff ν)) ∧ ∀ x ∈ D.X, z * w234091.v778588 c (w456816 C ∘ I) x ^ k = eval (C.θ 3 x) Q
def w207828 (y : w295602 D.n ℝ) (α : w427199 D.n ℚ) : Prop := ∃ M k', 0 < M ∧ 3 ∣ M ∧ v568754.w654877 D M (C.θ M) k' ∧ k' + C.r M ≤ R ∧
  (∀ i, D.w387038 M k (v728589 α k (w456816 C i))) ∧ w671894 R (w767558 D (C.θ M)) ∧ w119390 R (C.θ M y) ∧ w119390 R (C.θ 3 y) ∧ ∀ i,
    w309431 D (w123946 R) k (C.θ M) (fun x j => w456816 C i x ^ (k' - 1) * w456816 C j x) ∧
    w309431 D (w123946 R) k (C.θ M) fun x j => w456816 C i x ^ (k' - 1) * v728589 α k (w456816 C j) x
structure w094256 (ζ z : ℂ) (y : w295602 D.n ℝ) (α : w427199 D.n ℚ) : Prop where
  sd : w224615 D R ∧ w145145 D R y ∧ w599178 R α ∧ c.N + k + C.r 3 ≤ R
  w942977 : w486039 C c k ζ z ∧ w376745 C c k R z
  w962180 : w042715 D y α
  w978985 : w207828 C k R y α
end
def w562011 : Prop := w592139 fun _ C c k => ∀ R z ζ, w376745 C c k R z → w182391 C ζ → w871030 R ≤ ℚ⟮ζ⟯ → w486039 C c k ζ z
def w332746 : Prop := w592139 fun D C c k => ∀ R ζ z y α, w094256 C c k R ζ z y α → ∃ (Ω : Type) (_ : CommRing Ω) (_ : Algebra ℂ Ω) (w608293 : w581521.w624951.w580425 Ω c.N)
  (τ : w902096 D →ₐ[ℂ] Ω) (e : Ω) (K : w870640) (c₀ : ℕ) (t : Fin (C.r 3) → w902096 D), IsDomain Ω ∧ w608293.Loc ∧ e ≠ 0 ∧ (w261621 K (A 250 R) ∧ c₀ ≤ A 250 R) ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = w456816 C i) ∧ (∃ I, w608293.ev (w608293.w874362 ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → w581521.N.w117227 K (w608293.w515110 (fun i => e * τ (t i)) M ∪ w608293.w515110 (fun f : {f : w902096 D // ∃ g a, w802580 D q g ∧ (v481252 D g y = y ∧
    v593690 (w871030 R) q α g) ∧ f.1 = z • w128421 C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def w933428 : Prop := w592139 fun D C c k => ∀ R ζ z y α, w094256 C c k R ζ z y α → w671894 R (w767558 D (C.θ 3)) → Le R 320 fun c₀ => ∀ q, 0 < q →
  ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧ w153745 p ((q + 2) ^ c₀) ∧ w524790 ((c.N + 1) * k + 1) p ∧ ∀ g, w387423 D q g →
    (v481252 D g y = y ∧ v593690 (w871030 R) q α g) → ∀ a, ∀ x ∈ D.X, p.eval₂ (w059768 (C.θ 3 x)) (n * (z * w128421 C c k g a x)) = 0
variable (F : ℕ → ℕ)
def w102134 {D : w063846} (C : D.v410370) (R : ℕ) : Prop := w224615 D R ∧ w317122 D 3 R ∧ w123946 R (C.ζ 3) ∧ w671894 R (w767558 D (C.θ 3)) ∧ ∃ c k z y,
  v568754.w654877 D 3 (C.θ 3) k ∧ c.N + k + C.r 3 ≤ R ∧ w376745 C c k R z ∧ w145145 D R y ∧
    ∀ B ≥ R, ∀ q ≤ B, ∀ α, 0 < q → w387423 D q α → w599178 B α → w207828 C k (F B) y α
def w481345 : Prop := ∀ F, w265480 F → ∀ (D : w063846) (C : D.v410370) R, w102134 F C R → w399838.H.w790695 (w733626 F R) C
def w569763 : Prop := ∀ F, w265480 F → ∀ S, w451509 F S → w276988.w296332 F → w463310.w609263 F → w463310.w026662 F S → w463310.w108483 F S → w561525.w054992 (w733626 F) →
  ∀ D R, w224615 D R → w102134 (w733626^[3] F) (S.C D) (w733626^[3] F R)
def w876214 : Prop := ∀ F (D : w063846) (C : D.v410370) R k, w102134 F C R → (∀ i, D.w387038 3 k fun y => C.θ 3 y i) →
  ∃ ζ, w123946 (A 1 R) ζ ∧ w236842 (fun h : w581521.H.w876214 ∧ ∀ i, D.w387038 3 k fun y => C.θ 3 y i => h.1 D C k h.2) ζ
end w399838.w624951
