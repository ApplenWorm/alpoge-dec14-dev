module
public import P.M86291

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix

def w106353 {κ μ S : Type} [Fintype κ] [DecidableEq κ] [CommRing S] (r : ℕ) (rel : μ → MvPolynomial κ ℤ) (z : κ → S)
    (P : S → Prop) : Prop := ∃ (B : Finset κ) (e : B → μ), B.card + r = card κ ∧
  P (Matrix.of fun i j : B => aeval z (pderiv (j : κ) (rel (e i)))).det

def w824930 : Prop := ∀ (K κ μ σ : Type) [Field K] [CharZero K] [Fintype κ] [DecidableEq κ] [Fintype σ]
  (z : κ → K) (t : σ → κ) (rel : μ → MvPolynomial κ ℤ) (q : Ideal (MvPolynomial κ ℚ)) (f : MvPolynomial σ ℚ),
  AlgebraicIndependent ℚ (z ∘ t) → (∀ k, IsIntegral (w364882.w978860 (z ∘ t)) (z k)) →
  IsIntegrallyClosed (w364882.w978860 z) →
  RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) → q.IsPrime →
  RingHom.ker (aeval (R := ℚ) z) ≤ q → Prime f → q.comap (rename t) = Ideal.span {f} →
    w106353 (card σ) rel (X : κ → MvPolynomial κ ℚ) (· ∉ q)

def w052728 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Fintype κ] (P : MvPolynomial κ ℤ), ∃ Q : MvPolynomial κ ℤ,
  ∀ (H S : Type) [CommRing H] [CommRing S] (x : H →+* S) (δ : H → S) (z : κ → H), (p : S) = 0 →
    v160468.w221475 p x 1 δ → δ (aeval z P) = aeval (x ∘ z) Q + ∑ l, aeval (x ∘ z) (pderiv l P) ^ p * δ (z l)

def w070170 : Prop := ∀ (p : ℕ) [Fact p.Prime] (H S κ μ σ : Type) [CommRing H] [Field S] [CharP S p] [Fintype κ]
  [DecidableEq κ] [Fintype σ] (O : ValuationSubring S) (x : H →+* S) (z : κ → H) (t : σ → κ)
  (rel : μ → MvPolynomial κ ℤ), (∀ i, aeval z (rel i) = 0) → (∀ k, x (z k) ∈ O) →
  w106353 (card σ) rel (x ∘ z) (O.valuation · = 1) →
  (∀ ξ : σ → S, ∃ δ, v160468.w221475 p x 1 δ ∧ ∀ j, δ (z (t j)) = ξ j) →
    ∃ δ, v160468.w221475 p x 1 δ ∧ ∀ k, δ (z k) ∈ O

def w770598 : Prop := ∀ (A : Type) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  (F q : Polynomial A) (Δ : A) (N : ℕ), F.Monic → Δ ≠ 0 → Polynomial.C Δ ∈ Ideal.span {F, F.derivative} →
  (∀ (S : Type) [Field S] (i : A →+* S) (O : ValuationSubring S) (f : A) (y : S), Function.Injective i → Prime f →
    f ∣ Δ → (∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)) → F.eval₂ i y = 0 → q.eval₂ i y / i Δ ^ N ∈ O) →
  Polynomial.C (Δ ^ N) ∣ (F.derivative * q) %ₘ F

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Field K] [CharZero K]

def w335257 (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S] (x : Option ι → S) (q : β × α × α) : S :=
  x none * x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2)

structure v717034 (s ρ : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  w083519 : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  res : MvPolynomial (Fin (n + 1)) ℤ
  off : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ w596923 s F ∧ v992012 s Δ ∧ (∀ o, w596923 s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ v992012 s res ∧ v992012 s off
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 ∧ res ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  point : ∃ i j, ∀ (S : Type) [CommRing S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ), aeval t Δ = D →
    F.eval₂ (aeval t).toRingHom y = 0 → let x := fun o => D⁻¹.1 * (num o).eval₂ (aeval t).toRingHom y
    let z := fun k => D⁻¹.1 * (w083519 k).eval₂ (aeval t).toRingHom y
    w440010 w (x ∘ some) ∧ IsUnit (x none * x (u i) * x (v j)) ∧ (∀ j, t j = ∑ q, ℓ j q * w335257 ρ θ u x q) ∧
      z ∘ base = t ∧ (∀ q, z (product q) = lead * w335257 ρ θ u x q) ∧ (∀ i, aeval z (rel i) = 0) ∧
      ∀ k, (eqn k).eval₂ (aeval t).toRingHom (z k) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ base) Δ = 0 →
    aeval (z ∘ base ∘ Fin.succ) res ≠ 0 → w106353 (n + 2) rel z (· ≠ 0)
  w069986 : ∀ (L : Type) [Field L] (x : ι → L), w440010 w x → aeval x off ≠ 0 → ∃ (t : Fin (n + 2) → L) (y : L),
    aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

def v717034.w738162 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : v717034 s ρ w θ u v n)
    (b p₀ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (d m : ℕ) (z : Fin d → ι → w357961.w080701.w702044 p) (i : β),
  (∀ j, w440010 w (z j)) → ∃ c : MvPolynomial ι (w357961.w080701.w702044 p), (∀ j, aeval (z j) c ≠ 0) ∧ ∀ j a,
    ∃ P : MvPolynomial (Option (Fin (n + 2))) (w357961.w080701.w702044 p),
      P.IsWeightedHomogeneous (fun o => o.elim π.wt fun _ => 1) ((p + b) * m + (π.F.natDegree - 1) * π.wt) ∧
      ∀ (S : Type) [CommRing S] [Algebra (w357961.w080701.w702044 p) S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ),
        aeval t π.Δ = D → π.F.eval₂ (aeval t).toRingHom y = 0 →
        let x := fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y
        aeval (fun o : Option _ => o.elim y t) P = π.F.derivative.eval₂ (aeval t).toRingHom y *
          (aeval (x ∘ some) c * (x (v j) * x (θ a)) ^ p * x (u i) ^ b * x none ^ (p + b)) ^ m

def w079217 : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s s' ρ b n : ℕ)
  (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : v717034 s' ρ w θ u v n), (∃ a, w (θ a) = 1) →
    w409181 s ρ b w θ u v → π.w738162 b (s + 2 ^ s')

variable (G : ℕ → ℕ)

def w272288 : Prop := ∀ (E : w198150) (s ρ : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.w889322 s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    ∃ n, Nonempty (v717034 (G s) ρ w θ u v n)

def w023806 : Prop := w052728 → w070170
def w607030 : Prop := w070170 → w770598 → w079217
def w827218 : Prop := w824930 → ∀ G G', v383889 1 G G' → v483322 G → w272288 G'
def w788409 : Prop := w079217 → ∀ G G', Lift G G' → v483322 G → w715775 G → w272288 G →
  w112445 G'

end w439130.w611278.w960669
