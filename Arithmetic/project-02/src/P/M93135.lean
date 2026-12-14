module
public import P.M51105

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open MvPolynomial w439130.V.w618655
open Fintype (card)

def w157710 {τ R : Type} [CommRing R] (w : τ → R) (x : R) (ν : Polynomial (MvPolynomial τ ℤ)) : R :=
  ν.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom x

def w673211 (g : ℕ) {τ R : Type} [CommRing R] (w : τ → R) (x : R) : Prop :=
  ∃ ν : Polynomial (MvPolynomial τ ℤ), w596923 g ν ∧ (∃ k, aeval w (ν.coeff k) ≠ 0) ∧ w157710 w x ν = 0

def w292010 (g : ℕ) {ι : Type} (S : Set (MvPolynomial ι ℤ)) : Prop := ∀ q ∈ S, v992012 g q

def w922406 {ι R : Type} [CommRing R] (S : Set (MvPolynomial ι ℤ)) (x : ι → R) : Prop := ∀ q ∈ S, aeval x q = 0

def w090242 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (x : ι → WittVector p K) : Prop := w922406 S x ∧ (aeval x D).coeff 0 ≠ 0

structure v810778 (ι : Type) where
  T : Finset ι
  ν : {l // l ∉ T} → Polynomial (MvPolynomial T ℤ)
  E : MvPolynomial ι ℤ

namespace v810778
variable {ι : Type} (𝒟 : v810778 ι)

def rel (l : {l // l ∉ 𝒟.T}) : MvPolynomial ι ℤ := w157710 (fun i : 𝒟.T => X i.1) (X l.1) (𝒟.ν l)

variable [Fintype ι] [DecidableEq ι]

def v511422 : MvPolynomial ι ℤ := ∏ l, w157710 (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l))

def lead : MvPolynomial ι ℤ := ∏ l, rename Subtype.val (𝒟.ν l).leadingCoeff

structure v686540 (g : ℕ) : Prop where
  card_le : card ι ≤ g
  bounded : ∀ l, w596923 g (𝒟.ν l)
  pos : ∀ l, 0 < (𝒟.ν l).natDegree
  w792418 : v992012 g 𝒟.E
  w531426 : 𝒟.v511422 ∣ 𝒟.E
  w654845 : 𝒟.lead ∣ 𝒟.E

omit [Fintype ι] [DecidableEq ι] in
structure w470615 {F : Type} [CommRing F] (t : ι → F) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) : Prop where
  zero : w922406 (Set.range 𝒟.rel) t
  ne_zero : aeval t 𝒟.E ≠ 0
  dvd : D ∣ 𝒟.E
  inside : ∀ (R : Type) [CommRing R] [IsDomain R] (x : ι → R), w922406 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 →
    w922406 S x
end v810778

def w883086 : Prop := ∀ (τ : Type) (g e j : ℕ) (ν : Polynomial (MvPolynomial τ ℤ)), w596923 g ν →
  0 < ν.natDegree → j ≤ e → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ e * Polynomial.X ^ j = q * ν + r ∧ r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      (∀ k, v992012 (e * (g + 1)) (q.coeff k) ∧ v992012 (e * (g + 1)) (r.coeff k)) ∧ (j < ν.natDegree → q = 0)

def v692391 : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (t : ι → F),
  w536890 g (fun l : T => t l) → ∃ i ∈ T, w673211 g (fun l : T.erase i => t l) (t i)

def w927302 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (ν : Polynomial (WittVector p K)) (a : K), ν.leadingCoeff.coeff 0 ≠ 0 → ν.eval₂ WittVector.constantCoeff a = 0 →
    (Polynomial.derivative ν).eval₂ WittVector.constantCoeff a ≠ 0 → ∃ y, ν.eval y = 0 ∧ y.coeff 0 = a

variable (G : ℕ → ℕ)

def w685558 : Prop := ∀ (τ : Type) (g : ℕ) (ν h : Polynomial (MvPolynomial τ ℤ)), w596923 g ν →
  w596923 g h → 0 < ν.natDegree → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ g * h = q * ν + r ∧ r.natDegree < ν.natDegree ∧ w596923 (G g) r

def v253241 : Prop := ∀ (τ β : Type) [Fintype β] (g : ℕ) (ν : β → Polynomial (MvPolynomial τ ℤ))
  (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)), card β ≤ g → (∀ b, w596923 g (ν b) ∧ 0 < (ν b).natDegree) →
  w596923 g h → h.Monic → ∃ (χ : Polynomial (MvPolynomial τ ℤ)) (e : ℕ), w596923 (G g) χ ∧
    χ.leadingCoeff = (∏ b, (ν b).leadingCoeff) ^ e ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (w : τ → R) (x : β → R)
      (z : R), (∀ b, w157710 w (x b) (ν b) = 0) → w157710 (Sum.elim x w) z h = 0 → w157710 w z χ = 0

def w377882 : Prop := ∀ (τ F : Type) [Field F] [CharZero F] (g : ℕ) (w : τ → F) (x : F), w673211 g w x →
  ∃ ν : Polynomial (MvPolynomial τ ℤ), w596923 (G g) ν ∧ 0 < ν.natDegree ∧ aeval w ν.leadingCoeff ≠ 0 ∧
    w157710 w x ν = 0 ∧ w157710 w x (Polynomial.derivative ν) ≠ 0

def v518328 : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (i : ι)
  (t : ι → F) (x : F), i ∈ T → w673211 g (fun l : T.erase i => t l) (t i) → w673211 g (fun l : T => t l) x →
    w673211 (G g) (fun l : T.erase i => t l) x

def w444852 : Prop := ∀ (ι : Type) [Fintype ι] (g : ℕ), card ι ≤ g →
  ∃ s : Finset (MvPolynomial ι ℤ), s.card ≤ G g ∧ ∀ q, v992012 g q → q ∈ s

def w209125 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F) (T : Finset ι), card ι ≤ g → w292010 g S →
  v992012 g D → w922406 S t → aeval t D ≠ 0 → (∀ l ∉ T, w673211 g (fun i : T => t i) (t l)) →
    (∃ 𝒟 : v810778 ι, 𝒟.v686540 (G g) ∧ 𝒟.w470615 t S D) ∨ w536890 (G g) fun i : T => t i

def w815477 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F), card ι ≤ g → w292010 g S → v992012 g D →
  w922406 S t → aeval t D ≠ 0 → ∃ 𝒟 : v810778 ι, 𝒟.v686540 (G g) ∧ 𝒟.w470615 t S D

def w727291 {μ ι : Type} [Fintype μ] [Fintype ι] (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F),
    card μ + card ι ≤ g → w292010 g S → v992012 g D → w922406 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), w292010 (G g) S' ∧ v992012 (G g) D' ∧
      w922406 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
        [CharP K p] (y : μ → WittVector p K), w090242 S' D' y → ∃ x, w090242 S D x ∧ x ∘ e = y

def w506806 : Prop := ∀ (μ : Type) [Fintype μ], w727291 G (some : μ → Option μ)

def v717034 : Prop := ∀ (μ ι : Type) [Fintype μ] [Fintype ι] (e : μ → ι), w727291 G e

def w566634 : Prop := w883086 → ∀ G G', Lift G G' → w685558 G'
def w222860 : Prop := w883086 → ∀ G G', Lift G G' → v253241 G'
def w502795 : Prop := ∀ G G', Lift G G' → w377882 G'
def w276543 : Prop := ∀ G G', Lift G G' → v253241 G → w377882 G → v518328 G'
def w167558 : Prop := ∀ G G', Lift G G' → w444852 G'
def w841490 : Prop := ∀ G G', Lift G G' → v253241 G → w377882 G → w444852 G → w209125 G'
def w916577 : Prop := v692391 → ∀ G G', v383889 1 G G' → v518328 G → w209125 G → w815477 G'
def w882396 : Prop := w927302 → ∀ G G', Lift G G' → w685558 G → v253241 G → w377882 G →
  w444852 G → w506806 G'
def w036368 : Prop := ∀ G G', v383889 1 G G' → w506806 G → v717034 G'

end w439130.w250134.w618655
