import P.M85510

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w357961.w080701 (w702044)

section Defs
variable (p : ℕ) [Fact p.Prime]
def v978183 : MvPolynomial (Fin 2) (w702044 p) :=
  (WittVector.teichmuller p (X 0 : MvPolynomial (Fin 2) (w702044 p)) + WittVector.teichmuller p (X 1)).coeff 1
variable {p} {S : Type} [CommRing S] [Algebra (w702044 p) S]
def w616948 (x y : WittVector p S) : S := x.coeff 0 ^ p * y.coeff 1 - y.coeff 0 ^ p * x.coeff 1
def v449027 (B A : MvPolynomial (Fin 2) (w702044 p)) (x y : WittVector p S) : S :=
  aeval ![x.coeff 0, y.coeff 0] B * w616948 x y + x.coeff 0 ^ p * y.coeff 0 ^ p * aeval ![x.coeff 0, y.coeff 0] A
def w628215 (B A : MvPolynomial (Fin 2) (w702044 p)) : Prop :=
  ∃ δ : ℕ, B.IsHomogeneous δ ∧ A.IsHomogeneous δ ∧ p ≤ 2 * δ + 1 ∧ 2 * δ ≤ p + 1
variable (p) in
def w280380 {ι σ 𝒲 : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ)
    (E : ℝ) (V : 𝒲 → ℝ) : Submodule (w702044 p) (w090445 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (w702044 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (w271546 p _ _ 1 D ⊓ w271546 p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
end Defs

abbrev v943885 (r : ℕ) : Type := Fin 3 × Bool × Fin (r ^ 2) × Fin (r ^ 3 + 1) ⊕ Fin 3
abbrev w667447 (r : ℕ) : Type := Fin 2 ⊕ v943885 r × Fin 5
namespace v943885
variable {r : ℕ} (f : v943885 r)
def v761929 : Fin 3 := f.elim (·.1) id
def shift : Bool := f.elim (·.2.1) fun _ => false
def e : ℕ := f.elim (fun x => x.2.2.1 + 1) fun _ => 1
def k : ℕ := f.elim (fun x => x.2.2.2) fun _ => r
def v668546 : Fin 5 → ℕ := f.elim (fun _ => ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7]) fun _ => ![1, 2, r + 2, 7, 7]
def w185648 (i : Fin 5) : MvPolynomial (w667447 r) ℤ := X (.inr (f, i))
def v206528 : MvPolynomial (w667447 r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)] f.v761929
def snd : MvPolynomial (w667447 r) ℤ := ![X (.inl 1), X (.inl 0), X (.inl 0)] f.v761929
def v791575 : MvPolynomial (w667447 r) ℤ := if f.shift then f.w185648 3 else 1
def top : MvPolynomial (w667447 r) ℤ := if f.shift then f.w185648 3 * f.v206528 - f.w185648 4 * f.snd else f.v206528
def v748800 : MvPolynomial (w667447 r) ℤ :=
  (f.w185648 2 * f.top) ^ f.e - f.w185648 0 ^ f.k * (f.w185648 1 * (f.v791575 * f.snd)) ^ f.e
def v489398 : Fin 6 → MvPolynomial (w667447 r) ℤ := ![f.v206528, f.snd, f.top, f.w185648 0, f.w185648 1, f.w185648 2]
def w393435 : Fin 6 → ℕ := ![1, 1, if f.shift then 8 else 1, f.v668546 0, f.v668546 1, f.v668546 2]
def lead : MvPolynomial (w667447 r) ℤ := f.v791575 ^ 2 * f.w185648 2 ^ f.e * f.top ^ (f.e - 1)
def w014387 : ℕ := (if f.shift then 14 else 0) + f.e * f.v668546 2 + (f.e - 1) * f.w393435 2
def w750065 (o : Fin 6 → ℝ) : ℝ := f.e * o 5 + (f.e - 1) * o 2
structure w827823 (o : Fin 6 → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ o s
  least : o 1 ≤ o 0 ∧ o 1 ≤ o 2 ∧ (f.shift = false → o 2 = o 0)
  rel : f.e * (o 5 + o 2) = f.k * o 3 + f.e * (o 4 + o 1)
  w464261 : G + o 3 ≤ o 2 + o 1 ∧ G + o 4 ≤ o 2 + o 1 ∧ G + o 5 ≤ o 2 + o 1 ∧ (f.shift = true → G ≤ 2 * o 1)
end v943885
def v668546 (r : ℕ) : w667447 r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.v668546 x.2
def w807820 (r : ℕ) : ℕ := 8 * (r + 1) ^ 3

def w672365 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (v978183 p).IsHomogeneous p ∧
  ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] (x y : WittVector p S),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (v978183 p) ∧
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 ∧ (-x).coeff 1 = -x.coeff 1
def w230229 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (B A : Fin 2 → MvPolynomial (Fin 2) (w702044 p)) (c : w702044 p), c ≠ 0 ∧
  (∀ i, w628215 (B i) (A i) ∧ (X 0 + X 1) ^ p ∣ X 1 ^ p * A i - B i * v978183 p) ∧
  B 1 * A 0 - B 0 * A 1 = C c * (X 0 + X 1) ^ p
def w838412 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ B A : Fin 2 → Fin 3 → MvPolynomial (Fin 2) (w702044 p),
  (∀ i v, w628215 (B i v) (A i v)) ∧ (∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] (a b : WittVector p S) i v,
    v449027 (B i v) (A i v) (![a, b, a + b] v) (![b, a, a] v) = v449027 (B i 0) (A i 0) a b) ∧
  ∀ a b : v608917 p, IsUnit (a * b * (a + b)) → ∃ i, v449027 (B i 0) (A i 0) a b ≠ 0
def w466060 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι κ 𝒲 : Type) (w : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
  (g : Fin 6 → MvPolynomial ι ℤ) (m : Fin 6 → ℕ) (o : 𝒲 → Fin 6 → ℝ) (D T k E' : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
  (Λ : MvPolynomial ι ℤ) (P : w090445 p 2 ι) (use : Finset (Fin 6 → Fin (T * D + 1))), (∀ v s, 0 ≤ o v s) →
  (∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) → w899055 p 2 Λ * P ∈ w271546 p _ _ 1 D →
  w899055 p 2 Λ * P ∈ w280380 p w g m o D E V ⊔ w712334 p 2 D ρ → T * E ≤ E' → 3 * T * D + 12 ≤ k →
  (∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) →
  w011663 p 2 k ρ w (Λ ^ T) (fun ψ => ∏ s, g s ^ (ψ s : ℕ)) (fun ψ => ∑ s, (ψ s : ℕ) * m s) use E' (P ^ T)
def w189600 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (f : v943885 r) (𝒲 : Type) (o : 𝒲 → Fin 6 → ℝ) (G : 𝒲 → ℝ)
  (B A : MvPolynomial (Fin 2) (w702044 p)), p ≠ 2 → f.e < p → w628215 B A → (∀ v, f.w827823 (o v) (G v)) →
  v449027 B A (symbol p 2 f.v206528) (symbol p 2 f.snd) ∈ w271546 p _ (w702044 p) 1 3 ∧
  w899055 p 2 f.lead * v449027 B A (symbol p 2 f.v206528) (symbol p 2 f.snd) ∈ w271546 p _ (w702044 p) 1 (w807820 r) ⊓
    (w280380 p (v668546 r) f.v489398 f.w393435 o (w807820 r) (f.w014387 + 5 / 2 + 1 / (2 * p))
      (fun v => f.w750065 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ w712334 p 2 (w807820 r) v943885.v748800)
def w698235 : Prop := ∀ (r T k : ℕ) (f : v943885 r), 0 < T → 50 * T * w807820 r ≤ k →
  (∀ l, 0 < v668546 r l ∧ v668546 r l ≤ k) ∧ (∃ D, w232148 k (v668546 r) f.v748800 D) ∧
  w232148 k (v668546 r) (f.lead ^ T) (T * f.w014387) ∧
  (∀ s, (f.v489398 s).totalDegree ≤ 2 ∧ (f.v489398 s).IsWeightedHomogeneous (v668546 r) (f.w393435 s)) ∧
  ∀ ψ : Fin 6 → Fin (T * w807820 r + 1),
    w232148 k (v668546 r) (∏ s, f.v489398 s ^ (ψ s : ℕ)) (∑ s, (ψ s : ℕ) * f.w393435 s)

def w750346 : Prop := w672365 → w230229
def w265599 : Prop := w672365 → w230229 → w838412
def w046173 : Prop := w672365 → w189600

end w439130.Flat.v033979
