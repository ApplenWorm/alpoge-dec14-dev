import P.M47533
import P.M30371

noncomputable section

namespace w403962.w487073.v801307

open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module _root_.w351061
open w403962.w759676 (w330045 w938307 v576004 w128597 w072006
    w008463)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def w363468 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (w330045 K n (α ⊕ β)), 𝒳 ≤ w271546 p _ K 1 k ∧ 𝒳 ≤ w271546 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ w271546 p (fun _ : α ⊕ β => n) K 1 k,
      w128597 p K n den ^ E * (Q - w072006 p K n u ^ a * B) ∈
        w439130.w783971 p K n k (w008463 p K n den num) * w271546 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      w128597 p K n den ^ E * w199037 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ w439130.w783971 p K n k (w008463 p K n den num)) * w271546 p _ K 1 k

def w138391 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → w330045 K n (α ⊕ β)) (A : Fin m → w330045 K n α)
      (h : MvPolynomial σ K),
    (∀ i, P i ∈ w271546 p _ K τ γ ∧ P i ∈ w271546 p _ K 1 k ∧ R i ∈ w271546 p _ K 1 k ∧ A i ∈ w271546 p _ K 1 k ∧
      w938307 p K n den num (P i - w072006 p K n u * R i)) ∧
    h ≠ 0 ∧ h.IsHomogeneous κ ∧
    w938307 p K n den num
      (w128597 p K n den * w199037 p _ K (rename (fun s => Sum.inl (e s)) h) -
        ∑ i, v576004 p K n .inl (A i) * P i)

structure w980936 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) : Prop where
  discr : w439130.v896959.w627752 F ≤ ρ * J
  small : ∀ g, w439130.v896959.w168457 (c g) ≤ ρ * J
  size : ∀ l, w439130.v896959.w168457 (z l) ≤ τ l * J ∧ τ l ≤ k
  w330723 : w002467 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, w002467 c (z ∘ .inl) den * z (.inr l) = w002467 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ w439130.v023688 M ≤ k * J

def w655542 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧
    (∀ a, w439130.v896959.w168457 (H.coeff a) ≤ r) ∧ eval y H = 0

abbrev w195809 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def w101214 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    β ⊕ Bool ⊕ μ × μ → MvPolynomial (w195809 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev w033810 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2

abbrev w658867 (ζ φ : Type) : Type := Option (φ × Bool × ζ)

def w033810.v796865 {ι φ : Type} (f : φ) (s : Bool) : w033810 ι φ :=
  .inr (.inl (f, if s then 1 else 0))

def w033810.v412643 {σ ν φ : Type} (o : Option σ) : w033810 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def w604323 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : w033810 ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4) (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (w033810.v796865 f s) ^ A * D *
    ∏ f' ∈ Finset.univ.erase f, β f'

def w807485 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : w413887 γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ w033810 ι φ) ℤ)
    (num : w658867 ζ φ → MvPolynomial (Option γ ⊕ w033810 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : w033810 ι φ → R),
    (IsUnit (w002467 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → w678977 c t Θ 𝒜.W = 0 →
      let D := w002467 c t 𝒜.D
      let β := fun f => w678977 c t Θ (𝒜.β f)
      (IsUnit (w002467 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
        (∀ f, IsUnit (β f)) ∧ (∀ f s, IsUnit (x (w033810.v796865 f s))) ∧
        (∀ j, IsUnit (x (.inr (.inr j)))) ∧ IsUnit (w604323 A x D β 2 true)) ∧
      w002467 c' x den * x (.inl none) ^ e * ∏ f, β f =
        w002467 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) *
          w604323 A x D β 2 true ∧
      (IsUnit (w002467 c' x den) → ∀ w : w658867 ζ φ → R,
        (∀ l, w002467 c' x den * w l = w002467 c' x (num l)) ↔
          (∀ f s i, D * w (some (f, s, i)) =
              x (w033810.v796865 f s) * w678977 c t Θ (𝒜.z f i)) ∧
          x (.inr (.inr 1)) * w604323 A x D β 2 true =
            x (.inr (.inr 0)) *
              (w604323 A x D β 3 false + w none * w604323 A x D β 2 true))

def w911012 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * w439130.v896959.w627752 F

def w960397 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ w439130.v896959.w168457 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

end w403962.w487073.v801307
