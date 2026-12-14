import P.M98841
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def v156560 (τ : w300491 g) (x : w613553 g → ℝ) : ℝ := x ⬝ᵥ w814766 τ *ᵥ x

def w680026 : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) v017302 →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def w758923 : Prop := ∀ (g : ℕ) (a : w901829 g), a.v014755 → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def w316957 : Prop := w468798.w585370 → w468798.w153466 → w468798.w710860 → w680026 → w758923
def w231960 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ w499241 g, (∀ (γ : w467740 g) x, v156560 (v089970 γ.1 τ) (w154094 ℝ γ *ᵥ x) = v156560 τ x) ∧
  (∀ B, 1 ≤ B → w488775 B (w040329 τ) → w488775 (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ w499241 g,
    (∀ (B μ : ℝ) (A : v460876 g ℝ), 0 ≤ μ → w488775 B (w040329 τ) → w488775 B (w040329 τ') → (∀ x, v156560 τ' (A *ᵥ x) ≤ μ ^ 2 * v156560 τ x) →
      w488775 (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : w467740 g, Eqv κ (v089970 γ.1 τ) (v089970 γ.1 τ')) ∧
      (∀ B, w488775 B (w040329 τ) → w488775 (κ * B) (w040329 τ')) ∧
      ∀ (B : ℝ) (γ : w467740 g), τ' = v089970 γ.1 τ → w488775 B (w040329 τ) → w488775 (C * B * κ) γ.1 ∧ w488775 (C * B * κ) (γ⁻¹).1
def w617879 : Prop := v804937 → v972529 → w231960
def w613667 : Prop := ∀ (g : ℕ) (β : ℂ → w541248 g), AnalyticOnNhd ℂ β v017302 → Set.MapsTo β v017302 (w624951 g) → ∀ u₀ ∈ v017302, ∀ u ∈ v017302,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def w413829 : Prop := w758923 → w231960 → w613667
def w722121 : Prop := ∀ (g k : ℕ) (a : w901829 g), a.v014755 → (∀ b, w175802 v393366 k a b → b.v014755 ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : w541248 g → w541248 g'), AnalyticOnNhd ℂ f (w624951 g) → Set.MapsTo f (w624951 g) (w624951 g') →
      (a.map f).v014755 ∧ w175802 v393366 k (a.map f) (b.map f)) ∧
  (∀ b : w901829 g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → v393366 a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* w467740 g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, w175802 v393366 k a (a.map (w177209 (ρ δ)))) → v968609 A m γ → w175802 v393366 (m * (k + 1) + 1) a (a.map (w177209 (ρ γ)))
def w338331 : Prop := w468798.w153466 → w468798.w710860 → w883580 → w758923 → w231960 → w722121
def w460411 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), w385141 4 (T - 1) →
  (∀ n : ℕ, w488775 (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def w453472 : Prop := ∀ (g m : ℕ) (β : ℂ → w541248 g), AnalyticOnNhd ℂ β v017302 → Set.MapsTo β v017302 (w624951 g) → 0 < m →
  (∀ u ∈ v017302, β (u + m) = β u) → ∃ b, w977758 β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def w908051 : Prop := w758923 → w231960 → w453472
def w660163 : Prop := ∀ (g m : ℕ) (β : ℂ → w541248 g) (T : w467740 g), AnalyticOnNhd ℂ β v017302 → Set.MapsTo β v017302 (w624951 g) → 0 < m →
  w217070 4 T.1 1 → (∀ u ∈ v017302, β (u + m) = w177209 T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ w238469 (T.1 - 1) ∧
    (T = 1 → ∃ b, w977758 β b) ∧ (w470272 β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (v089970 T.1 (sym (β I))) ∧
    ∀ b, w977758 β b → Eqv (4 * m) (sym (β I)) (sym b)
def w358812 : Prop := w468798.w153466 → w468798.w710860 → w231960 → w613667 → w460411 → w453472 → w660163
def w459012 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (w052118 g (Option d) e)) (Γ : Subgroup (w467740 g)) (X r : ℝ) (y : d → ℂ), w925139 h S Γ → w539166 S → w080832 X S Γ →
  (∀ u ∈ v017302, eval (w617739 r y u) h ≠ 0) → (∀ u ∈ v017302, ∀ q, (w617739 r y u, q) ∈ S → ∃ β, v782116 S r y β ∧ β u = q) ∧
    ∀ β, v782116 S r y β → (∀ β', v782116 S r y β' → ∀ γ ∈ Γ, β' I = w468274 γ (β I) → ∀ u ∈ v017302, β' u = w468274 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ v017302, β (u + m) = w468274 T (β u)
def w175945 : Prop := w468798.w153466 → w468798.w710860 → w468798.w526187 → w312634 → w459012
def w472343 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)) (b : d → ℂ), w925139 h S Γ → w539166 S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def w061495 : Prop := w468798.w153466 → w468798.w710860 → w758923 → w231960 → w472343
def w973852 : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def w411425 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), v074912 X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (w965520 h)
def w241819 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → v074912 X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (w965520 h) ≠ 0
def w226838 : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def w380002 : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → v074912 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := w617739 r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ v017302, eval (w617739 r y u) (w965520 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → w953472 (w965520 h) b o') ∧ eval o D ≠ 0 ∧ (w095070 (w965520 h) b o).Finite ∧
    (w095070 (w965520 h) b o).Nonempty ∧ ((w095070 (w965520 h) b o).ncard : ℝ) ≤ X ∧ w615345 (w095070 (w965520 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → w022443 (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def w319670 : Prop := w771909 → w973852 → w411425 → w241819 → w380002

def w864931 : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → v460876 g R) →ₐ[R] v460876 (g + g) R, (∀ a, φ a = w322391 a) ∧
    (∀ a : Bool → v460876 g R, (w322391 a)ᵀ = w322391 fun j => (a j)ᵀ) ∧ w322391 (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → v460876 g R) i j p q, w322391 a (Sum.map (v602423 i) (v602423 i) p) (Sum.map (v602423 j) (v602423 j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : w768082 (g + g), ∃ j p, x = Sum.map (v602423 j) (v602423 j) p) ∧
  ∃ φ : (Bool → w467740 g) →* w467740 (g + g), ∀ γ, (φ γ).1 = w322391 fun j => (γ j).1
def w166321 : Prop := ∀ g, (∀ j, ∃ π : w541248 (g + g) →L[ℂ] w541248 g, ∀ v, π v = w701003 j v) ∧
  (∃ ι : (Bool → w541248 g) →L[ℂ] w541248 (g + g), ∀ v, ι v = w325479 v) ∧ (∀ j, Set.MapsTo (w701003 j) (w624951 (g + g)) (w624951 g)) ∧
  ∀ v : Bool → w541248 g, (∀ j, w701003 j (w325479 v) = v j) ∧ ((∀ j, v j ∈ w624951 g) → w325479 v ∈ w624951 (g + g) ∧
    w990159 (w325479 v) = w322391 (fun j => w990159 (v j)) ∧
    (∀ (γ : w467740 (g + g)) (δ : Bool → w467740 g), γ.1 = w322391 (fun j => (δ j).1) →
      w177209 γ (w325479 v) = w325479 fun j => w177209 (δ j) (v j)) ∧
    ∀ κ (v' : Bool → w541248 g), (∀ j, v' j ∈ w624951 g) → Eqv κ (sym (w325479 v)) (sym (w325479 v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def w940536 : Prop := v804937 → w468798.w153466 → w468798.w710860 → w864931 → w166321
def w188776 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (w052118 g d e))
  (Γ : Bool → Subgroup (w467740 g)), (∀ j, w925139 h (S j) (Γ j) ∧ w539166 (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (w467740 (g + g))) (ρ : Bool → Γ' →* w467740 g),
    w925139 h {p | ∃ v, p.2.1 = w325479 v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = w322391 fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → w467740 g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def w991711 : Prop := w468798.w153466 → w864931 → w166321 → w188776
def w664723 : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → w046834 K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def w330708 : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : w468798.w286859 g p), ∃ R' : w468798.w286859 g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.w832235 a = kroneckerMap (· * ·) (R.w832235 a) 1 + kroneckerMap (· * ·) 1 (R.w832235 a)
def w809048 : Prop := w468798.w383021 → w468798.w710860 → w330708
def w632514 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)), w925139 h S Γ → w539166 S → IsConnected S → ∀ Λ : Set (w662671 g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, w416691 γ * y * w416691 γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (w387423 (w990159 p.2.1 - w990159 q.2.1) (w990159 p.2.1 - w990159 q.2.1)) Λ
def w701942 : Prop := w468798.w522359 → w330708 → w468798.w961996 → w632514
def w792789 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)), w925139 h S Γ → w539166 S → IsConnected S → ∃ Z : v460876 g ℝ, (∀ γ ∈ Γ, w919917 ℝ γ Z = Z) ∧
    ∀ p ∈ S, w468798.w059217 Γ (w990159 p.2.1 - Z)
def w700561 : Prop := w468798.w710860 → w468798.w776300 → w468798.w455217 → w311857 → w792789
def w869194 {d e : Type} (S : Set (w052118 (g + g) d e)) : Set (Bool → w300491 g) := (fun p j => sym (w701003 j p.2.1)) '' S
def w328428 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 (g + g) d e))
  (Γ : Subgroup (w467740 (g + g))) (ρ : Bool → Γ →* w467740 g), w925139 h S Γ → w539166 S → IsConnected S → w036615 S Γ ρ →
  (∀ γ ∈ Γ, w217070 4 γ.1 1) → w889322 ρ (w869194 S)
def w049762 : Prop := w468798.w153466 → w864931 → w166321 → w632514 → w792789 → w328428

structure w161820 {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* w467740 g) (𝒯 : Set (Bool → w300491 g)) (A : Set G) (a : w901829 g)
    (τ₀ : Bool → w300491 g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  w002935 : w889322 ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.v014755 ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, w175802 v393366 k a (a.map (w177209 (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (v089970 (ρ j γ).1 (τ₀ j))
  w596958 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), w261936 𝔥 (τ false) ∧ v699124 (𝔥 : Set (v460876 g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def w076158 : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 (g + g) (Option d) e)) (Γ : Subgroup (w467740 (g + g)))
  (ρ : Bool → Γ →* w467740 g), 2 ≤ X → v074912 X h → MvPolynomial.X none ∣ h → w925139 (w965520 h) S Γ → w539166 S → IsConnected S →
  w036615 S Γ ρ → (∀ γ ∈ Γ, w217070 4 γ.1 1) → w080832 X S Γ → w864335 c₀ X S →
  ∃ r y n β w443008 T A a τ₀, w482298 (w965520 h) S Γ ρ X r y n β w443008 T ∧ w161820 c₀ ρ (w869194 S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : w467740 g, w488775 (Real.exp (X ^ c)) (w040329 (v089970 α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (v089970 (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, w977758 (fun u => w701003 j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def w071543 : Prop := w468798.w153466 → w468798.w710860 → w468798.w106873 → w883580 → w422311 → w764888 → w231960 → w722121 → w660163 → w459012 → w472343 → w226838 → w380002 →
  w166321 → w328428 → w076158
end w810138.w527224
