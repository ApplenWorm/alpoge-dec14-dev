import P.M66203
import P.M55391

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V w357961 w357961.w560388.w846893 NumberField Module
  w439130.V.w618655 w413887
open w439130.v896959 (w168457 w627752)
open w357961.w080701 (w702044)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def w011551 {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (w702044 p) S]
    (β : WittVector p S)
    (R : v129527 (w702044 p) fun _ : ζ => n) (z : w300491 p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (w702044 p) _ z R

def w393499 {γ σ ν ζ φ : Type} (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e
    : ℕ)
    (c : γ → WittVector p (w702044 p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → v129527 (w702044 p) fun _ : σ => n) (R : Fin m → φ → v129527 (w702044 p) fun _ : ζ => n)
    (h : MvPolynomial σ (w702044 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ w271546 p _ _ 1 k ∧ ∀ f, R i f ∈ w271546 p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] (x : w300491 p (σ ⊕ ν) S)
        (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → w300491 p ζ S),
          let c' := fun g => WittVector.map (algebraMap (w702044 p) S) (c g)
      (w002467 c' x 𝒜.D).coeff 0 ≠ 0 → w678977 c' x Θ 𝒜.W = 0 →
      (∀ f i, w002467 c' x 𝒜.D * Z f i = w678977 c' x Θ (𝒜.z f i)) →
      (∀ f, w002467 c' x 𝒜.D * β f = w678977 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = w011551 (β f) (R i f) (Z f)) ∧
        ev (w702044 p) _ (fun l => x (.inl l)) (w199037 p (fun _ : σ => n) _ h) =
          ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) * q i

def w686262 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
      (𝒜 : w413887 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n →
        n + card σ + d ≤ a →
    𝒜.w940079 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, w215010 I c → w393499 𝒜 p n
        k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → w003258.w080016 g 𝒜 → 1 ≤
        g * δ → C ≤ g → 1 ≤
      (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ w003258.w649349 𝒜 I d e δ C r ρ

def w475745 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n →
      w763284 d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def w225078 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), w627752 F ≤ ρ * J → (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, w168457 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w439130.v023688 (Algebra.norm ℤ (z (u j))) / J)) →
        M ≠ 0 → w439130.v023688 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧ (∀ x, ∏ i, σ i x =
          ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (w080701.w702044 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, w199037 p _ _ (X (u j, i))) ^ g j) s,
        ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def w026081 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤
      g → v992012 g den →
  (∀ l, v992012 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w487073.v801307.w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        b * w439130.v023688 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (w080701.w702044 p),
      w759676.w128597 p _ n (β := β) (w487073.v801307.specialize (s ∘ c) den) ≠ 0 →
      w487073.v801307.w363468 p _ n (w487073.v801307.specialize (s ∘ c) den)
      (fun l => w487073.v801307.specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    w487073.v801307.w655542 κ (r * J) fun i => z (.inl (e i))

def w978890 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
      v992012 g den →
  (∀ l, v992012 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w487073.v801307.w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤
        w439130.v023688 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (w080701.w702044 p),
      w487073.v801307.w138391 p _ n (w487073.v801307.specialize (s ∘ c) den)
          (fun l => w487073.v801307.specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    w487073.v801307.w655542 κ (r * J) fun i => z (.inl (e i))

def w791046 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    [Nonempty φ]
  (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
      w487073.v801307.w807485 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → w003258.w080016 g 𝒜 →
      v992012 g den →
      v992012 g cof →
  (∀ l, v992012 g (num l)) → ∀ (p : ℕ) [Fact p.Prime]
      (c' : Option γ → WittVector p (w080701.w702044 p))
    (c : γ → WittVector p (w080701.w702044 p)), (∀ g, c' (some g) = c' none * c g) →
        w393499 𝒜 p n k e c →
    ∀ (τ : w487073.v801307.w033810 (σ ⊕ ν) φ ⊕ w487073.v801307.w658867 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s
        →
      (∀ f, τ (.inl (w487073.v801307.w033810.v796865 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2))))
          ≤ s' ∧ ∀ i,
          τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, w487073.v801307.w138391 p _ n (w487073.v801307.specialize c' den)
        (fun l => w487073.v801307.specialize c' (num l)) w487073.v801307.w033810.v412643
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def w727102 : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k,
  ∀ (p : ℕ) [Fact p.Prime], e < p → ∀ (K : Type) [Field K] [CharP K p] [Infinite K]
    (Q : w759676.w330045 K n (Fin s)), Q ≠ 0 → Q ∈ w271546 p _ K 1 k → ∃ (m : ℕ) (J : Fin m → v174850
        fun _ : Fin s =>
      n) (A : Fin m → w759676.w330045 K n (Fin s)) (h : MvPolynomial (Fin s) K), h ≠ 0 ∧
          h.totalDegree ≤ e ∧
      w199037 p _ K h = ∑ i, A i * D p K (J i) Q ∧ ∀ i, v957260 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧
              A i ∈ w271546 p _ K 1 e

end Rational

section Covers
open Polynomial

def w548939 : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
  (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, w494645.w685856 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
        w494645.w685856 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    w494645.w685856 p K n x c (WittVector.teichmuller p u) → w494645.w685856 p K n x
        c' θ

def w980967 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤
  G (N + M + k) ∧ 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω)
      (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : v129527 K fun _ : ζ => n),
    (∀ i, (w494645.w152110 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j =
        x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ w271546 p _ K 1 k →
    ∑ i, (w494645.w152110 ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈
        w494645.w714333 p K n x k'

def w058917 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧
  0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : w413887 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
        (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.w940079 I →
            w494645.w754724 E τ →
    w494645.w608149 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w702044 p)) (e :
        ℕ), w215010 I c →
      w393499 𝒜 p n k e c → w393499 ℬ p n k' e c
end Covers

def w426908 (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', v155653 a G G' → P G'

structure w627152 : Prop where
  height : w426908 w439130.V.w618655.w332159
  w156835 : w426908 w003258.w709533
  residue : w426908 w003258.w973198
  short : w426908 w003258.w854760
  algebra : w426908 w003258.w615660
  w378697 : w426908 w003258.w338079
  merge : w426908 w003258.w583528
  w215121 : w426908 w003258.w341158
  weights : w426908 w003258.w029875
  base : w426908 w003258.w923546
  w518335 : w426908 w003258.w221508
  input : w426908 w791046

def w455966 : Prop := ∀ a G G', v155653 a G G' → w475745 G → w225078 G'
def w544675 : Prop := ∀ a G G', v155653 a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  w225078 G → w003258.w615660 G → w003258.w854760 G →
      w003258.w709533 G →
      w026081 a G'
def w434309 : Prop := ∀ a G G', v155653 a G G' → w003258.w338079 G →
    w003258.w709533 G →
  w026081 a G → w978890 a G'
def w100131 : Prop := ∀ a G G', v155653 a G G' → w978890 a G → w003258.w583528 G →
  w003258.w341158 G → w791046 G → w003258.w709533 G →
      w439130.V.w618655.w332159 G →
      w686262 a G' (· = 1)
def w279314 : Prop := ∀ a G G', v155653 a G G' → w548939 a G'
def w892539 : Prop := ∀ a G G', v155653 a G G' → w548939 a G → w980967 a G'
def w606916 : Prop := ∀ a G G', v155653 a G G' → w980967 a G → w058917 a G'
def w469761 : Prop := w003258.w080762 → ∀ a G G', v155653 a G G' →
    w003258.w029875 G →
  w003258.w923546 G → w058917 a G → w686262 a G (· = 1) →
      w686262 a G' fun _ => True
def w275595 : Prop := ∀ a i b Q, (w522146 a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (w522146 a)^[i + 1] b

end w403962.w820376.w057328
