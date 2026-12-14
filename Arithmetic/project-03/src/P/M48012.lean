module
public import P.M38282

@[expose] public section

noncomputable section
namespace w387988.w897473
open Module IntermediateField Finset

def v224228 {R : Type} [CommRing R] [Algebra ℚ R] (δ : R → R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1

def w669333 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ i, MvPolynomial.X i * ∑ β ∈ p.support, MvPolynomial.monomial β (D i (p.coeff β))

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]

structure v938478 (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) : Type 1 where
  E : Type
  [field : Field E]
  [charZero : CharZero E]
  [algebra : Algebra k E]
  [algebra' : Algebra P.L E]
  [w719260 : IsScalarTower k P.L E]
  y : K →ₐ[k] E
  independent : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent P.L (y ∘ f)
  adjoin_eq : adjoin P.L (Set.range y) = ⊤
  pd : 𝓑.v185394 ⊕ ι → Derivation k E E
  w871231 : ∀ j c, pd j (algebraMap P.L E c) = algebraMap P.L E (P.pd j c)
  w286263 : ∀ j f, pd j (y f) = 0

attribute [instance] v938478.field v938478.charZero v938478.algebra v938478.algebra' v938478.w719260

variable {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)

def v938478.v901826 (p : 𝓑.v185394 ⊕ ι) : Y.E := Y.y 𝓑.t - algebraMap P.L Y.E (P.x p 𝓑.t)

def v938478.kernel (p : 𝓑.v185394 ⊕ ι) : Y.E := (∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l)) / Y.v901826 p

def v688224 (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (i : ι) (j : 𝓑.v185394) : P.L :=
  ∑ a, v821038 P (.inr i) a * v239065 P a (P.x (.inl j) 𝓑.t)

def v938478.v798554 (i : ι) (n : ℕ) : Y.E :=
  ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr i))^[n] (Y.kernel (.inr i) - ∑ j, v688224 P i j • Y.kernel (.inl j))

def v938478.w767877 {M : Type} [Fintype M] (p : M → ι) : PowerSeries (MvPolynomial M Y.E) :=
  v224228 (w669333 fun i g => ∑ j, v688224 P (p i) j • Y.pd (.inl j) g)
    (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.v798554 (p i) 0))

structure w262670 : Type 1 where
  Λ : Type
  O : Λ → Subalgebra P.L Y.E
  pt : 𝓑.v185394 ⊕ ι ↪ Λ
  inf : Λ
  w658998 : ∀ p, pt p ≠ inf
  const : ∀ f, (∀ l, f ∈ O l) → ∃ c, algebraMap P.L Y.E c = f
  w050415 : ∀ j l, ∀ f ∈ O l, Y.pd j f ∈ O l
  w621610 : ∀ p l, l ≠ pt p → l ≠ inf → Y.kernel p ∈ O l
  w912437 : ∀ p, Y.kernel p - (Y.v901826 p)⁻¹ ∈ O (pt p)
  w602747 : ∀ r : 𝓑.v185394 ⊕ ι →₀ P.L, (r.sum fun p c => c • Y.kernel p) ∈ O inf ↔ (r.sum fun p c => c • v821038 P p) = 0
  inf_split : ∀ (r : 𝓑.v185394 ⊕ ι →₀ P.L) (h : Y.E), (∀ l, l ≠ inf → h ∈ O l) →
    (r.sum fun p c => c • Y.kernel p) + h ∈ O inf → ∃ c, algebraMap P.L Y.E c = h
  w488423 : ∀ p, O (pt p) →ₐ[P.L] PowerSeries P.L
  w405222 : ∀ p, Y.v901826 p ≠ 0
  w486123 : ∀ p, Y.v901826 p ∈ O (pt p)
  inv_mem : ∀ p p', p ≠ p' → (Y.v901826 p')⁻¹ ∈ O (pt p)
  w566108 : ∀ p l, Y.y (𝓑.ω l) ∈ O (pt p)
  w090390 : ∀ p, w488423 p ⟨_, w486123 p⟩ = PowerSeries.X
  w804205 : ∀ p l n, PowerSeries.coeff n (w488423 p ⟨_, w566108 p l⟩) =
    ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l))
  div_mem : ∀ p f, PowerSeries.constantCoeff (w488423 p f) = 0 → (f : Y.E) / Y.v901826 p ∈ O (pt p)

open Classical in
def w262670.coeff {Y : v938478 P} (𝒪 : w262670 Y) (p : 𝓑.v185394 ⊕ ι) (n : ℕ) (f : Y.E) : P.L :=
  if h : f ∈ 𝒪.O (𝒪.pt p) then PowerSeries.coeff n (𝒪.w488423 p ⟨f, h⟩) else 0

def v938478.w178487 (l : ι) (n : ℕ) (i : ι) : Y.E :=
  Y.v798554 l n - if l = i then (Y.v901826 (.inr i))⁻¹ ^ (n + 1) else 0

structure w233111 (e : ℕ) where
  O : Subalgebra P.L Y.E
  mat : O →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L
  w050415 : ∀ j, ∀ f ∈ O, Y.pd j f ∈ O
  w678673 : ∀ j (f : O), mat ⟨_, w050415 j f f.2⟩ = (mat f).map (P.pd j)
  w621610 : ∀ p, Y.kernel p ∈ O
  w187763 : ∀ p a b, mat ⟨_, w621610 p⟩ a b ∈ P.v121055 {p}
  w647850 : ∀ p, (mat ⟨_, w621610 p⟩).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹

open Classical in
def w233111.v915987 {Y : v938478 P} {e : ℕ} (Φ : w233111 Y e) (f : Y.E) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  if h : f ∈ Φ.O then Φ.mat ⟨f, h⟩ else 0

def v938478.w011663 {M : Type} [Fintype M] (p : M → ι) (κ : PowerSeries (MvPolynomial M P.L))
    (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)) : Prop :=
  (∀ l n, PowerSeries.X ^ (n + 1) ∣ γ l n) ∧ ∀ m β, (PowerSeries.coeff m (Y.w767877 p)).coeff β =
    algebraMap P.L Y.E ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ n ∈ range m, (PowerSeries.coeff m (γ l n)).coeff β • Y.v798554 (p l) n
end Defs

def w261602 : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (δ : Derivation ℚ R R),
  (∀ f g, v224228 δ (f + g) = v224228 δ f * v224228 δ g) ∧ (∀ f, δ f = 0 → v224228 δ f = w968657 f) ∧
  (∀ f z m, δ z = f * z → z * PowerSeries.coeff m (v224228 δ f) = ((m.factorial : ℚ)⁻¹) • δ^[m] z) ∧
  ∀ (R₀ ι : Type) [CommRing R₀] [Algebra ℚ R₀] [Fintype ι] [DecidableEq ι] (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀), (∀ g, Φ (δ g) = (Φ g).map δ₀) → ∀ f,
      (Matrix.of fun a b => PowerSeries.mk fun m => Φ (PowerSeries.coeff m (v224228 δ f)) a b).det =
        v224228 δ₀ (Φ f).trace

def w897914 : Prop := ∀ (E M : Type) [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E),
  (∃ δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E), ∀ p, δ p = w669333 (fun i => D i) p) ∧
  ∀ (E' : Type) [CommRing E'] [Algebra ℚ E'] (D' : M → Derivation ℚ E' E') (φ : E →+* E'),
    (∀ i g, D' i (φ g) = φ (D i g)) → ∀ f m,
      PowerSeries.coeff m (v224228 (w669333 fun i => D' i) (MvPolynomial.map φ f)) =
        MvPolynomial.map φ (PowerSeries.coeff m (v224228 (w669333 fun i => D i) f))

def w721881 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K) (ι : Type)
  [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P), Nonempty (w262670 Y)

def w999279 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K) (ι : Type)
  [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (e : ℕ), Nonempty (w233111 Y e)

def w580557 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι : Type) [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (𝒪 : w262670 Y),
    (∀ l n i, Y.w178487 l n i ∈ 𝒪.O (𝒪.pt (.inr i))) ∧
    (∀ l n v, v ∉ Set.range 𝒪.pt → Y.v798554 l n ∈ 𝒪.O v) ∧
    (∀ l j, Y.v798554 l 0 + v688224 P l j • (Y.v901826 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ (I : Finset ι) (m : ℕ) (f : Y.E), (∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v) →
      (∀ j, Y.v901826 (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) → (∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i))) →
      (∀ i ∈ I, Y.v901826 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) → ∃ c : P.L, f = algebraMap P.L Y.E c +
        ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.v901826 (.inr i) ^ m * f) • Y.v798554 i n

def w043691 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (𝒪 : w262670 Y) (p : M ↪ ι),
    (∀ m β v, (∀ j, v ≠ 𝒪.pt (.inl j)) → (∀ i, v ≠ 𝒪.pt (.inr (p i))) →
      (PowerSeries.coeff m (Y.w767877 p)).coeff β ∈ 𝒪.O v) ∧
    (∀ m β j, Y.v901826 (.inl j) * (PowerSeries.coeff m (Y.w767877 p)).coeff β ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ i, ∃ χ : PowerSeries (MvPolynomial M Y.E), (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      Y.w767877 p = w968657 (MvPolynomial.X i * MvPolynomial.C (Y.v901826 (.inr (p i)))⁻¹) * χ

def w281135 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (𝒪 : w262670 Y) (p : M ↪ ι),
    ∃ κ γ χ, Y.w011663 p κ γ ∧ w909978 MvPolynomial.X
      (fun l n i j => MvPolynomial.C (𝒪.coeff (.inr (p i)) j (Y.w178487 (p l) n (p i)))) κ γ χ

def w158153 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (e : ℕ) (Φ : w233111 Y e)
  (p : M ↪ ι) (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
    Y.w011663 p κ γ → ∀ n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (v597120 P e)) *
        (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
          γ l j • (Φ.v915987 (Y.v798554 (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
      w968657 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) * w929602 P p (v597120 P e)

def w864007 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P)
  (p : M ↪ ι),
    (∀ 𝒪 : w262670 Y, ∃ Γ, ∀ S, w561820 P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      𝒪.coeff (.inr (p i)) j (Y.w178487 (p l) n (p i)) ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3) ∧
    ∀ (e : ℕ) (Φ : w233111 Y e), ∃ Γ, ∀ S, w561820 P p Γ S → ∀ (l : M) (n : ℕ) a b,
      Φ.v915987 (Y.v798554 (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def w236094 : Prop := w989958 → w261602
def w367373 : Prop := w389901 → w963766 → w580557
def w601130 : Prop := w261602 → w897914 → w580557 → w043691
def w437282 : Prop := w580557 → w043691 → w281135
def w147383 : Prop := w261602 → w897914 → w158153
def w106508 : Prop :=
  w922596 → w721881 → w999279 → w281135 → w158153 → w864007 → w015888

end w387988.w897473
