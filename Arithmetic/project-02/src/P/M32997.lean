module
public import P.M00728
public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v879065
open w351061 NumberField Height MvPolynomial Module Matrix w439130.V.w618655 w439130.V.w618655.Field w439130.V.w618655.w798481 w439130.V.w564828.v879065
open w439130.V.w214750.v518328 w439130.V.w214750.v126221
open Fintype (card)
variable (G : ℕ → ℕ)

def w082413 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (k : ℕ),
  ht ((minpoly ℚ x).coeff k) ≤ finrank ℚ F * (ht x + 1)

def w828372 : Prop := ∀ (X : w289150) (g : ℕ) (μ F : Type) [Fintype μ] [Field F] [CharZero F] (x : μ → F)
  (f : μ → MvPolynomial (X.ι ⊕ Unit) ℤ), X.v074912 g → (∀ l, v992012 g (f l)) →
  (∀ l, aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (f l) = 0 ∧
    aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (pderiv (.inr ()) (f l)) ≠ 0) → card μ ≤ g →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : v298554 X.K K₁ X.s) (x' : μ → K₁)
      (z : v294081 K₁ F), v607959 X 𝒯 ∧ (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) ∧
      (∀ l, w854558 (G g) (algebraMap X.K K₁ ∘ X.y) (x' l) ∧ z.val (x' l) = x l) ∧
      (∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = X.z.val y) ∧
      ∀ e ≥ g, w536890 (G e) (X.z.val ∘ X.y) ∨ w845992 e (algebraMap X.K K₁ ∘ X.y) z

def w194035 : Prop := ∀ (X : w289150) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : v298554 X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.v074912 g → v607959 X 𝒯 →
  gen x = ⊤ → n + card μ + card B ≤ g → (∀ l, w854558 g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, w854558 g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, w693344 w107538 (u β) ≠ 0 ∧ w854558 g (algebraMap X.K K₁ ∘ X.y) (ι (w693344 w107538 (u β)))) →
    ∃ (n' : ℕ) (B' : Type) (_ : Fintype B') (t : Fin n' → μ) (u' : B' → Fin n' → K₁)
      (A : B' → Matrix (Fin n') (Fin n') K₁), n' ≤ card μ ∧ LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u' β k ≠ 0 ∧ w854558 g (algebraMap X.K K₁ ∘ X.y) (u' β k) ∧
        (∀ l, w854558 (G g) (algebraMap X.K K₁ ∘ X.y) (A β l k)) ∧
        ∀ a, 𝒯.D a (u' β k) / u' β k = ∑ l, 𝒯.D a (ι (x (t l))) * A β l k) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K₁ F), w845992 (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ a b,
        ∃ a' b', w449595 (fun β => z.val (ι (w693344 w107538 (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
          w449595 (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) a' b' +
            finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k)))))

def w830295 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.w262278 G g J →
  w133511 g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin X.s) (Fin X.s) ℚ, e.det ≠ 0 ∧
    w545283 E (v296260 E + J / (g + 1)) (fun f : Φ => X.z.val f) fun (f : Φ) a => (e *ᵥ X.row X.D f) a

def w394232 : Prop := ∀ (n N : ℕ) (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), 0 < N → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → w545283 E Λ f m →
    (∀ β k, w011663 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, w449595 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + G (n + N + card Φ))

def w980052 : Prop := ∀ (X : w289150) (g : ℕ) (J : ℝ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : v298554 X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.w262278 G g J →
  v607959 X 𝒯 → (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) → gen x = ⊤ →
  n + card μ + card B ≤ g → (∀ l, w854558 g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, w854558 g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, w693344 w107538 (u β) ≠ 0 ∧ w854558 g (algebraMap X.K K₁ ∘ X.y) (ι (w693344 w107538 (u β)))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K₁ F), w845992 (G g) (algebraMap X.K K₁ ∘ X.y) z →
    (∀ y ∈ X.z.A, z.val (algebraMap X.K K₁ y) = X.z.val y) → ∀ a b,
      w449595 (fun β => z.val (ι (w693344 w107538 (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
        Real.log |(discr F : ℝ)| + finrank ℚ F * (J / (g + 1))

def w016661 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, v992012 g (ρ i)) → (∀ k, v992012 g (p k) ∧ v992012 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      v732650 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      w536890 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, w015344 u v' (a w) ≠ 0) → (∀ w, w015344 u v' (b w) ≠ 0) →
        w449595 (w015344 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          Real.log |(discr F : ℝ)| + G g

def w363823 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), w260337 g P T → w360299 P T → card B ≤ g → (∀ β i, w913216 g P.x (u β i)) →
  (∀ β, P.w965591 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, w133511 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), finrank ℚ F ≤ g → (∀ f ∈ 𝒢, f ∈ z.A) →
      (w536890 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + Real.log |(discr F : ℝ)| + G g

def w992476 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : w874488.v748001 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w360299 P T → w260337 g P T → w855163 g 𝒞 →
    (∀ i, v992012 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, w440010 P.x y →
      w536890 (G g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.w372658 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G g

def w115899 : Prop := w866641 → w850248.w469660 → w030355 → ∀ G G', Lift G G' → v074912.v602443 G →
  w810085 G → w828372 G'
def w446897 : Prop := w866641 → w850248.w469660 → v665907.w639977 → ∀ G G', Lift G G' →
  v074912.v602443 G → w332159 G → w364625 G → w194035 G'
def w648150 : Prop := w625587 → w850248.w469660 → w564828.v131027.w110534 → v131027.w406620 →
  ∀ G G₁ H G', w199544 G G₁ H G' → v074912.v602443 G → w189488 G → (w139311 G fun _ => True) → v258121 G₁ H →
    w830295 G'
def w668433 : Prop := w735649 → w623690 → ∀ G G', Lift G G' → w394232 G'
def w085908 : Prop := w625587 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w194035 G →
  w276188 G → w830295 G → w394232 G → w980052 G'
def w211310 : Prop := w625587 → w120421 → w082413 → w116457 → ∀ G G₁ H G', w199544 G G₁ H G' →
  v074912.v602443 G → w747220 G → w828372 G → w980052 G → v258121 G₁ H → w990610 G'
def w650923 : Prop := v665907.w472291 → ∀ G G', Lift G G' → w332159 G → w747220 G → w990610 G →
  w291154 G' G'
def w371291 : Prop := ∀ G G', Lift G G' → w332159 G → w291154 G G → w016661 G'
def w485820 : Prop := ∀ G G', Lift G G' → w016661 G → w965511 G' G'
def w771891 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w632519 G → w291154 G G →
  w363823 G'
def w157843 : Prop := w874488.w739761 → w874488.w919304 → ∀ G G', Lift G G' → v074912.v602443 G →
  w659887 G → w626318 G → w363823 G → w992476 G'
def w810656 : Prop := w866641 → w850248.w469660 → ∀ G, w992476 G → w622430 G G

end w439130.V.w214750.v879065
