import P.M31363
import P.M96979
import P.M31546
import P.M58304

set_option autoImplicit false
noncomputable section
namespace w399838.w293061
open Matrix Complex MvPolynomial w581521 w581521.H w581521.w063846 NumberField
open w810138.w250134 (w455416 w377109 v436134 val w059768 w418758 w153745)
open w810138.w527224 (w521768)
open w810138.F (v343061)
open w299695 (E)
open w581521.H.w933133 (w141995)

def w943200 {σ L : Type} [Field L] (T : σ → L) (a : L) (X : ℕ) : Prop := ∃ p, w153745 p X ∧ p.eval₂ (w059768 T) a = 0
def w849025 : Prop := ∀ j R, w524132 R → R + 2 * j ≤ E 1 R → E j R ≤ A 3 R
def w033972 : Prop := ∀ (σ τ L : Type) [Fintype σ] [Fintype τ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w : τ → L) a (X ν : ℕ),
  w524132 X → Fintype.card τ ≤ X → 0 < ν → ν ≤ X → (∀ i, w943200 T (ν * w i) X) → w943200 w a X → w943200 T (ν ^ w810138.w250134.w036596.w022064 X * a) (E 1 X)
def w876214 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (X : ℕ), w524132 X →
  (∀ (q : Polynomial (MvPolynomial σ ℤ)) a, q.natDegree ≤ X → (∀ k, w418758 (q.coeff k) X (2 ^ X)) → q.eval₂ (w059768 T) a = 0 →
    w943200 T (w059768 T q.leadingCoeff * a) (E 1 X)) ∧
  ∀ s : Finset L, s.card ≤ X → (∀ a ∈ s, w943200 T a X) → (∃ p, w153745 p (E 1 X) ∧ ∀ a ∈ s, p.eval₂ (w059768 T) a = 0) ∧
    ∃ F, F ≠ 0 ∧ w418758 F (E 1 X) (2 ^ E 1 X) ∧ ∀ a ∈ s, w943200 T (w059768 T F / a) (E 2 X)
structure w551207 {κ : Type} (s : κ → ℂ) (G : w141995 κ) (pt : w377109 G.x →+* ℂ) (X Z : ℕ) : Prop where
  le : G.n ≤ X ∧ G.M ≤ X
  int : ∀ i, w943200 G.x (G.M * G.ξ i) X
  w455305 : ∀ j, w943200 G.ξ (G.x j) X
  ev : ∀ i, val pt (G.ξ i) = s i
  w938749 : ∀ a, w943200 G.x a Z → val pt a = 0 → a = 0
  rel : ∀ f : MvPolynomial κ ℤ, w418758 f X (2 ^ X) → aeval s f = 0 → aeval G.ξ f = 0
  alg : ∀ P : MvPolynomial κ ℂ, v071449 X P → eval s P = 0 → eval (fun i => G.j (G.ξ i)) P = 0
def w250492 : Prop := ∀ (κ : Type) [Fintype κ] (s : κ → ℂ) (k R : ℕ), w524132 R → Fintype.card κ ≤ R →
  ∃ G pt X, R ≤ X ∧ X ≤ E ((k + R + 9) * (R + 1)) R ∧ G.n ≤ R ∧ w551207 s G pt X (E k X)
def w314115 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K) (X Y : ℕ), w524132 X → n ≤ X →
  E (20 * n + 20) X ≤ Y → AlgebraicIndependent ℚ x → Φ.card ≤ X → (∀ φ ∈ Φ, φ ≠ 0 ∧ w943200 x φ X) → ∃ (Ψ : Finset K) (N e : ℕ),
    Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧ N ≤ Y ∧ e ≤ Y ∧ Ψ.card ≤ Y ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ w943200 x ψ Y) ∧
      ∀ a, ∃ t : Fin n → K, w145762 Ψ N e a t ∧ ∀ ψ ∈ Ψ, w943200 t (N * ψ) Y
def w435170 : Prop := ∀ n R : ℕ, w524132 R → n ≤ R → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, w810138.w250134.w357067 T (x i) Y (2 ^ Y)) →
  Module.finrank (v436134 T) (IntermediateField.adjoin (v436134 T) (Set.range x)) ≤ Y → (∀ φ : w377109 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ E 2 R ∧ ∀ 𝔪 : Ideal (w455416 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : w455416 T) ∈ 𝔪
def w839511 : Prop := ∀ (ζ : ℂ) R, w524132 R → IsIntegral ℤ ζ → w123946 R ζ → ∃ c : ℕ, c ≤ E 5 R ∧ 0 < c ∧ U.w027524 c ζ ∧
  (∀ O σ, O.valuation (c : ℂ) = 1 → w521768 O σ → σ ζ = ζ) ∧
  ∀ (k : w870640) [NumberField k], ∃ (k' : w870640) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * c

variable {D : w063846} (C : D.v410370) (ζ : ℂ)
def w784813 (R : ℕ) : Prop := ∀ c₀, ∃ 𝓟 : Set (MvPolynomial (Fin (C.r 3)) ℂ), (∀ P ∈ 𝓟, v071449 R P) ∧ ∀ u, w932892 C u →
  ((∀ P ∈ 𝓟, eval u P = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ v343061 (C.θ 3) c₀ x = u)
def w290879 (R : ℕ) : Prop := w524132 R ∧ C.r 3 + 2 ≤ R ∧ w123946 R ζ ∧ w784813 C R
def w651823 (m c : ℕ) : Prop := ∀ l Y (Λ : w046264 C ζ m l Y), 2 ≤ Y → ∀ x ∈ D.X, ∀ c₀, C.θ 3 x c₀ ≠ 0 → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, v343061 (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def w381504 (t : Bool) (m₀ m c : ℕ) : Prop := ∀ y (k : w870640) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.w231743 k y →
  C.v489348 k y η → w261936 D U y → D.v547096 U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (w839332 C y O ↔ ¬ t) ∧ (t → ∃ σ, w521768 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ v893965 C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ w529624 ∈ ℱ,
    ∃ (I : v167553 C m) (x : _) (k' : w870640) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ w588642 I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ w806987 I ζ m₀ c P' x y' v w529624 w
theorem w691462 (t : Bool) : H.w236753 t ↔ w608355 fun _ C ζ => ∀ m₀, w170503 C → ∃ m c, w381504 C ζ t m₀ m c := Iff.rfl
def w021657 : Prop := w608355 fun _ C ζ => ∀ m R, w290879 C ζ R → m ≤ R → w651823 C ζ m (A 3 R)
open Classical in
def w025473 : Prop := w608355 fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, w170503 C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (v343061 (C.θ 3) c₀ p)) →
  w524132 X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → w651823 C ζ m₀ X → (∀ ψ ∈ Ψ, w943200 t (N * ψ) X) →
  ∀ a m (I : v167553 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : w870640) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), w145762 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → w588642 I ζ x (fun i => y i) → E 9 X ≤ P → y I.z ≠ 0 →
    w261936 D U (x false) → D.v547096 U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → w806987 I ζ m₀ (E 9 X) P x y v 𝒬 w
def w236753 (t : Bool) : Prop := w608355 fun _ C ζ => ∀ m₀ R, w290879 C ζ R → m₀ ≤ R → w170503 C → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ w381504 C ζ t m₀ m c
def w167715 : Prop := w849025 → w876214 → w250492 → w435170 → w666396 → w273445 → w021657
def w147228 : Prop := w876214 → w334258 → w273445 → w193571 → w952300 → N.w632331 → w025473
def w052258 : Prop := w849025 → w839511 → w021657 → w334258 → w810138.w527224.w102575 → w810138.w527224.w064731 → w236753 true
def w846295 : Prop := w849025 → w033972 → w876214 → w250492 → w314115 → w839511 → w021657 → w025473 → w810138.w527224.w710439 → w810138.w527224.w064731 → w236753 false
end w399838.w293061
