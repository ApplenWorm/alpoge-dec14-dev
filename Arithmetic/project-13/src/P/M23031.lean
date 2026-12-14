import P.M25788

section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606 w439130.w966260.w738162 w439130.V.w618655
open w439130.w966260.v542217 (w007973 w092630)
open Fintype (card)

def w614688 {ι : Type} (m : ℕ) (i : ι) : v973332 fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def w203001 {ι : Type} (m : ℕ) (v : ι × Fin m) : v973332 fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def w124366 (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : w632181 (MvPolynomial (Fin n) K) n m) : w007973 K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => w614688 m (e.symm i)) (q.coeff b) *
    (∏ i, X (w614688 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (w125640 p i) b)) *
    ∏ v ∈ b.support, X (w203001 m (e.symm v.1, v.2)) ^ b v

def w438135 (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def w915254 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def w367982 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def w415517 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → w632181 (MvPolynomial (Fin n) K) n m) (q : w632181 (MvPolynomial (Fin n) K) n m) :
    w632181 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (w125640 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (w944057 p) b)) * ∏ v ∈ b.support, η v ^ b v

def w058364 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def w273422 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), w970494 p K → w234970 →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    w632181 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, w821299 (w944057 p) (w944057 p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * w944057 p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : w632181 (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ w438135 p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (w125640 p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    w821299 (w944057 p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, w821299 (w125640 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (w537215 p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (w125640 p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (w415517 p K D (W * p ^ m) (w367982 (p := p) (w915254 e ρ)) η
          q).coeff b = 0

def w645611 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : w632181 (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ w438135 p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (w125640 p i) b ≤ D * p ^ m) →
    ∀ a ∈ (w124366 p K e m D q).support, ∀ l, w731930 p a l ≤ (D + 1) * p ^ m

def w470453 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : w632181 (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (w125640 p i) b ≤ D * p ^ m) → q ≠ 0 → w124366 p K e m D q ≠ 0

def w509829 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      w632181 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : w300491 p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (w092630 p K x (Matrix.of fun i j => pderiv j (w915254 e ρ i)).det).coeff
        0 ^ (2 * w944057 p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (w092630 p K x (w915254 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : w632181 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (w125640 p i) b ≤ D * p ^ (2 ^ l)) → w821299 (w944057 p) w q →
  (∀ b, (∃ i, Finsupp.weight (w125640 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (w415517 p K D w (w367982 (p := p) (w915254 e ρ)) η q).coeff b = 0) →
  w936987 p (2 ^ l) K ρ (card ν * (l - y - 4)) (w124366 p K e (2 ^ l) D q)

def w813746 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  w735338 p K ∧ w442344 p K ∧ w752820 p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : w632181 (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ w438135 p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (w125640 p i) b ≤ D * p ^ m) → w821299 (w944057 p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, w821299 (w125640 p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (w537215 p _ m e' i₀ q)) →
  ∀ e' ε N, v190655 p D W e' ε N →
    w529072 p m K (w124366 p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def w649252 : Prop := w273422 → w645611 → w470453 →
  w509829 → w813746 → w691395

end w439130.V.v817492

end

end

section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893 w439130.V.w618655
open w439130.w966260.v542217 (w007973 w092630)
open w439130.w966260.Core (w647678)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def w433003 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : w007973 K (m + 1) ι :=
  (w092630 p K (w317477 p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def w573376 (x : w300491 p ι Ω) (v : v973332 fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def w881610 (T : Finset ι) (x : w300491 p ι Ω) :
    w007973 K (m + 1) ι →ₐ[K] MvPolynomial (v973332 fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (w573376 (m := m) x v) else X v
end Defs

def w618064 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : w300491 p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (w433003 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def w331910 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : w300491 p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (w007973 K (m + 1) ι)) (f : w007973 K (m + 1) ι) (s : MvPolynomial (v973332 fun _ : ι => m + 1) Ω),
    eval (w573376 x) s ≠ 0 →
    s * w881610 T x f ∈ Ideal.span (w881610 T x '' G) →
    ∃ s' : w007973 K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def w011524 : Prop := w618064 → w331910 → w503573

end w439130.V.v817492

end

end
